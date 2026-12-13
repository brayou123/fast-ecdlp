#pragma once

#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace toyec {

inline int mod(std::int64_t x, int p) {
    const auto r = x % p;
    return static_cast<int>(r < 0 ? r + p : r);
}

inline int inverse_mod(int a, int p) {
    std::int64_t old_r = mod(a, p), r = p;
    std::int64_t old_s = 1, s = 0;
    while (r != 0) {
        const std::int64_t q = old_r / r;
        const std::int64_t next_r = old_r - q * r;
        old_r = r;
        r = next_r;
        const std::int64_t next_s = old_s - q * s;
        old_s = s;
        s = next_s;
    }
    if (old_r != 1) throw std::runtime_error("attempted inversion of a non-unit");
    return mod(old_s, p);
}

struct Point {
    int x = 0;
    int y = 0;
    bool infinity = true;
};

class Curve {
public:
    Curve(int prime, int a, int b) : p_(prime), a_(mod(a, prime)), b_(mod(b, prime)) {
        if (p_ <= 3) throw std::runtime_error("toy field prime must exceed 3");

        std::vector<std::vector<int>> roots(static_cast<std::size_t>(p_));
        for (int y = 0; y < p_; ++y) {
            roots[static_cast<std::size_t>((static_cast<std::int64_t>(y) * y) % p_)].push_back(y);
        }

        points_.push_back(Point{}); // index 0 is the point at infinity
        for (int x = 0; x < p_; ++x) {
            const int x2 = mod(static_cast<std::int64_t>(x) * x, p_);
            const int x3 = mod(static_cast<std::int64_t>(x2) * x, p_);
            const int rhs = mod(static_cast<std::int64_t>(x3) +
                                    static_cast<std::int64_t>(a_) * x + b_,
                                p_);
            for (const int y : roots[static_cast<std::size_t>(rhs)]) {
                points_.push_back(Point{x, y, false});
            }
        }

        ids_.reserve(points_.size() * 2U);
        for (std::size_t i = 1; i < points_.size(); ++i) {
            ids_.emplace(key(points_[i]), static_cast<int>(i));
        }
    }

    int prime() const { return p_; }
    int size() const { return static_cast<int>(points_.size()); }
    const Point& point(int index) const { return points_.at(static_cast<std::size_t>(index)); }

    int index_of(const Point& point) const {
        if (point.infinity) return 0;
        const auto it = ids_.find(key(point));
        if (it == ids_.end()) throw std::runtime_error("group operation left the curve");
        return it->second;
    }

    int add_index(int lhs, int rhs) const {
        const Point& p1 = point(lhs);
        const Point& p2 = point(rhs);
        if (p1.infinity) return rhs;
        if (p2.infinity) return lhs;

        if (p1.x == p2.x && mod(static_cast<std::int64_t>(p1.y) + p2.y, p_) == 0) {
            return 0;
        }

        int numerator = 0;
        int denominator = 0;
        if (p1.x == p2.x && p1.y == p2.y) {
            numerator = mod(3LL * p1.x * p1.x + a_, p_);
            denominator = mod(2LL * p1.y, p_);
        } else {
            numerator = mod(static_cast<std::int64_t>(p2.y) - p1.y, p_);
            denominator = mod(static_cast<std::int64_t>(p2.x) - p1.x, p_);
        }

        const int slope = mod(static_cast<std::int64_t>(numerator) *
                                  inverse_mod(denominator, p_),
                              p_);
        const int x3 = mod(static_cast<std::int64_t>(slope) * slope - p1.x - p2.x, p_);
        const int y3 = mod(static_cast<std::int64_t>(slope) * (p1.x - x3) - p1.y, p_);
        return index_of(Point{x3, y3, false});
    }

    int negate_index(int index) const {
        if (index == 0) return 0;
        const Point& p = point(index);
        return index_of(Point{p.x, mod(-p.y, p_), false});
    }

    int subtract_index(int lhs, int rhs) const {
        return add_index(lhs, negate_index(rhs));
    }

    std::vector<int> factor_base(int x_bound) const {
        const int bound = std::clamp(x_bound, 0, p_);
        std::vector<int> out;
        for (std::size_t i = 1; i < points_.size(); ++i) {
            if (points_[i].x < bound) out.push_back(static_cast<int>(i));
        }
        return out;
    }

    std::vector<std::vector<int>> repeated_slots(int arity, int x_bound) const {
        const auto base = factor_base(x_bound);
        return std::vector<std::vector<int>>(static_cast<std::size_t>(arity), base);
    }

    // Exact reachability under ECDLP109's genericity rule:
    // before appending P_(k+1), the partial sum S_k must be nonzero and
    // x(S_k) must differ from x(P_(k+1)); every factor point is affine.
    // The final total is also required to be nonzero (the target is nonzero).
    std::vector<unsigned char> reachable_generic(const std::vector<std::vector<int>>& slots) const {
        std::vector<unsigned char> current(static_cast<std::size_t>(size()), 0);
        if (slots.empty()) return current;
        for (const int first : slots.front()) {
            if (first != 0) current[static_cast<std::size_t>(first)] = 1;
        }

        for (std::size_t slot_index = 1; slot_index < slots.size(); ++slot_index) {
            std::vector<unsigned char> next(static_cast<std::size_t>(size()), 0);
            for (int partial = 1; partial < size(); ++partial) {
                if (!current[static_cast<std::size_t>(partial)]) continue;
                const int partial_x = point(partial).x;
                for (const int factor : slots[slot_index]) {
                    if (factor == 0 || partial_x == point(factor).x) continue;
                    next[static_cast<std::size_t>(add_index(partial, factor))] = 1;
                }
            }
            current.swap(next);
        }
        current[0] = 0; // L109 requires the complete sum R to be nonzero.
        return current;
    }

    // Count every ordered generic tuple by its final sum. This is reusable for
    // all target points on the toy curve, rather than rerunning a search per R.
    std::vector<std::uint64_t> generic_count_sums(const std::vector<std::vector<int>>& slots) const {
        std::vector<std::uint64_t> current(static_cast<std::size_t>(size()), 0);
        if (slots.empty()) return current;
        for (const int first : slots.front()) {
            if (first != 0) ++current[static_cast<std::size_t>(first)];
        }

        for (std::size_t slot_index = 1; slot_index < slots.size(); ++slot_index) {
            std::vector<std::uint64_t> next(static_cast<std::size_t>(size()), 0);
            for (int partial = 1; partial < size(); ++partial) {
                const std::uint64_t multiplicity = current[static_cast<std::size_t>(partial)];
                if (multiplicity == 0) continue;
                const int partial_x = point(partial).x;
                for (const int factor : slots[slot_index]) {
                    if (factor == 0 || partial_x == point(factor).x) continue;
                    next[static_cast<std::size_t>(add_index(partial, factor))] += multiplicity;
                }
            }
            current.swap(next);
        }
        current[0] = 0;
        return current;
    }

    static int ceil_root(int n, int exponent) {
        int bound = 1;
        auto power_at_least_n = [n, exponent](int base) {
            std::int64_t value = 1;
            for (int i = 0; i < exponent; ++i) {
                value *= base;
                if (value >= n) return true;
            }
            return value >= n;
        };
        while (!power_at_least_n(bound)) ++bound;
        return bound;
    }

private:
    std::uint64_t key(const Point& point) const {
        return static_cast<std::uint64_t>(point.x) * static_cast<std::uint64_t>(p_) +
               static_cast<std::uint64_t>(point.y);
    }

    int p_;
    int a_;
    int b_;
    std::vector<Point> points_;
    std::unordered_map<std::uint64_t, int> ids_;
};

inline int count_ones(const std::vector<unsigned char>& bits) {
    return static_cast<int>(std::count(bits.begin(), bits.end(), static_cast<unsigned char>(1)));
}

inline int mod_power(int base, int exponent, int p) {
    int result = 1;
    int factor = mod(base, p);
    int e = exponent;
    while (e > 0) {
        if ((e & 1) != 0) result = mod(static_cast<std::int64_t>(result) * factor, p);
        factor = mod(static_cast<std::int64_t>(factor) * factor, p);
        e >>= 1;
    }
    return result;
}

} // namespace toyec
