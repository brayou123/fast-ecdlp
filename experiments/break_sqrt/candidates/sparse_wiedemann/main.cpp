#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <utility>
#include <vector>

namespace {
constexpr int kPrime = 65521;
constexpr int kDimension = 96;
constexpr int kRightHandSides = 5;
constexpr int kRetries = 24;

int add_mod(int a, int b) {
    const int value = a + b;
    return value >= kPrime ? value - kPrime : value;
}

int sub_mod(int a, int b) {
    const int value = a - b;
    return value < 0 ? value + kPrime : value;
}

int mul_mod(int a, int b) {
    return static_cast<int>((static_cast<std::int64_t>(a) * b) % kPrime);
}

int pow_mod(int base, int exponent) {
    int result = 1;
    int factor = base;
    int e = exponent;
    while (e > 0) {
        if ((e & 1) != 0) result = mul_mod(result, factor);
        factor = mul_mod(factor, factor);
        e >>= 1;
    }
    return result;
}

int inverse_mod(int value) {
    return pow_mod(value, kPrime - 2);
}

using Vector = std::vector<int>;
using SparseRow = std::vector<std::pair<int, int>>;
using SparseMatrix = std::vector<SparseRow>;

int dot(const Vector& lhs, const Vector& rhs) {
    int result = 0;
    for (int i = 0; i < static_cast<int>(lhs.size()); ++i) {
        result = add_mod(result, mul_mod(lhs[static_cast<std::size_t>(i)],
                                         rhs[static_cast<std::size_t>(i)]));
    }
    return result;
}

Vector matvec(const SparseMatrix& matrix, const Vector& vector) {
    Vector result(matrix.size(), 0);
    for (std::size_t row = 0; row < matrix.size(); ++row) {
        int sum = 0;
        for (const auto& [column, coefficient] : matrix[row]) {
            sum = add_mod(sum, mul_mod(coefficient, vector[static_cast<std::size_t>(column)]));
        }
        result[row] = sum;
    }
    return result;
}

SparseMatrix make_unit_lower_triangular(std::mt19937_64& rng) {
    SparseMatrix matrix(static_cast<std::size_t>(kDimension));
    std::uniform_int_distribution<int> coefficient(1, kPrime - 1);
    for (int row = 0; row < kDimension; ++row) {
        matrix[static_cast<std::size_t>(row)].push_back({row, 1});
        const int available = row;
        const int wanted = std::min(5, available);
        if (wanted == 0) continue;

        std::vector<int> columns(static_cast<std::size_t>(row));
        for (int j = 0; j < row; ++j) columns[static_cast<std::size_t>(j)] = j;
        std::shuffle(columns.begin(), columns.end(), rng);
        for (int j = 0; j < wanted; ++j) {
            matrix[static_cast<std::size_t>(row)].push_back(
                {columns[static_cast<std::size_t>(j)], coefficient(rng)});
        }
        std::sort(matrix[static_cast<std::size_t>(row)].begin(),
                  matrix[static_cast<std::size_t>(row)].end());
    }
    return matrix;
}

Vector forward_solve(const SparseMatrix& matrix, const Vector& rhs) {
    Vector solution(rhs.size(), 0);
    for (int row = 0; row < static_cast<int>(matrix.size()); ++row) {
        int value = rhs[static_cast<std::size_t>(row)];
        for (const auto& [column, coefficient] : matrix[static_cast<std::size_t>(row)]) {
            if (column < row) {
                value = sub_mod(value, mul_mod(coefficient, solution[static_cast<std::size_t>(column)]));
            }
        }
        // The diagonal is exactly one by construction.
        solution[static_cast<std::size_t>(row)] = value;
    }
    return solution;
}

std::vector<int> berlekamp_massey(const Vector& sequence) {
    const int length = static_cast<int>(sequence.size());
    std::vector<int> C(static_cast<std::size_t>(length + 1), 0);
    std::vector<int> B(static_cast<std::size_t>(length + 1), 0);
    C[0] = 1;
    B[0] = 1;
    int L = 0;
    int shift = 1;
    int previous_discrepancy = 1;

    for (int n = 0; n < length; ++n) {
        int discrepancy = sequence[static_cast<std::size_t>(n)];
        for (int i = 1; i <= L; ++i) {
            discrepancy = add_mod(
                discrepancy,
                mul_mod(C[static_cast<std::size_t>(i)],
                        sequence[static_cast<std::size_t>(n - i)]));
        }

        if (discrepancy == 0) {
            ++shift;
            continue;
        }

        const auto old_C = C;
        const int scale = mul_mod(discrepancy, inverse_mod(previous_discrepancy));
        for (int i = 0; i + shift <= length; ++i) {
            C[static_cast<std::size_t>(i + shift)] = sub_mod(
                C[static_cast<std::size_t>(i + shift)],
                mul_mod(scale, B[static_cast<std::size_t>(i)]));
        }

        if (2 * L <= n) {
            L = n + 1 - L;
            B = old_C;
            previous_discrepancy = discrepancy;
            shift = 1;
        } else {
            ++shift;
        }
    }

    C.resize(static_cast<std::size_t>(L + 1));
    return C;
}

bool wiedemann_solve(const SparseMatrix& matrix, const Vector& rhs,
                     std::mt19937_64& rng, Vector& solution) {
    const int n = static_cast<int>(matrix.size());
    std::uniform_int_distribution<int> field_element(0, kPrime - 1);

    for (int attempt = 0; attempt < kRetries; ++attempt) {
        Vector random_left(static_cast<std::size_t>(n));
        for (int& value : random_left) value = field_element(rng);

        Vector sequence(static_cast<std::size_t>(2 * n), 0);
        Vector krylov = rhs;
        for (int i = 0; i < 2 * n; ++i) {
            sequence[static_cast<std::size_t>(i)] = dot(random_left, krylov);
            krylov = matvec(matrix, krylov);
        }

        const auto polynomial = berlekamp_massey(sequence);
        const int degree = static_cast<int>(polynomial.size()) - 1;
        if (degree <= 0 || polynomial.back() == 0) continue;

        Vector polynomial_rhs(static_cast<std::size_t>(n), 0);
        krylov = rhs;
        // If q(t)=t^d+c1*t^(d-1)+...+c_d annihilates b, then
        // A^(-1)b = -c_d^(-1)*(A^(d-1)+c1*A^(d-2)+...+c_(d-1)I)b.
        for (int power = 0; power < degree; ++power) {
            const int coefficient = polynomial[static_cast<std::size_t>(degree - 1 - power)];
            for (int i = 0; i < n; ++i) {
                polynomial_rhs[static_cast<std::size_t>(i)] = add_mod(
                    polynomial_rhs[static_cast<std::size_t>(i)],
                    mul_mod(coefficient, krylov[static_cast<std::size_t>(i)]));
            }
            if (power + 1 < degree) krylov = matvec(matrix, krylov);
        }

        const int scale = sub_mod(0, inverse_mod(polynomial.back()));
        for (int& value : polynomial_rhs) value = mul_mod(value, scale);

        if (matvec(matrix, polynomial_rhs) == rhs) {
            solution = std::move(polynomial_rhs);
            return true;
        }
    }
    return false;
}

} // namespace

int main() {
    std::mt19937_64 rng(0x5EED5EEDULL);
    const SparseMatrix matrix = make_unit_lower_triangular(rng);
    int nonzero_entries = 0;
    int maximum_row_weight = 0;
    for (const auto& row : matrix) {
        nonzero_entries += static_cast<int>(row.size());
        maximum_row_weight = std::max(maximum_row_weight, static_cast<int>(row.size()));
    }

    int solved = 0;
    int verified = 0;
    for (int sample = 0; sample < kRightHandSides; ++sample) {
        Vector rhs(static_cast<std::size_t>(kDimension));
        for (int& value : rhs) value = static_cast<int>(rng() % kPrime);

        const Vector reference = forward_solve(matrix, rhs);
        Vector candidate;
        if (!wiedemann_solve(matrix, rhs, rng, candidate)) continue;
        ++solved;
        if (candidate == reference && matvec(matrix, candidate) == rhs) ++verified;
    }

    std::cout << "CANDIDATE=sparse_wiedemann_verified\n"
              << "FIELD_PRIME=" << kPrime << "\n"
              << "DIMENSION=" << kDimension << "\n"
              << "MAX_ROW_WEIGHT=" << maximum_row_weight << "\n"
              << "NONZERO_ENTRIES=" << nonzero_entries << "\n"
              << "RHS_COUNT=" << kRightHandSides << "\n"
              << "SOLVED=" << solved << "\n"
              << "VERIFIED=" << verified << "\n";

    if (verified == kRightHandSides) {
        std::cout << "CANDIDATE_RESULT=CONTROL_PASS\n"
                  << "CANDIDATE_REASON=All five sparse systems were recovered by a Wiedemann Krylov solve and verified against the original matrix.\n";
    } else {
        std::cout << "CANDIDATE_RESULT=CONTROL_FAIL\n"
                  << "CANDIDATE_REASON=At least one right-hand side failed recovery or direct verification after the configured random restarts.\n";
    }
    std::cout << "LIMITATION=This is a finite prime-field correctness test on unit lower-triangular sparse matrices; it does not prove an O(f^2) worst-case bound or solve the Semaev relation matrix.\n";
    return 0;
}
