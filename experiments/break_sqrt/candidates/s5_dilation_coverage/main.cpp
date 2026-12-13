#include "toy_ec.hpp"

#include <iomanip>
#include <iostream>

int main() {
    constexpr int p = 251; // prime, p == 3 (mod 4)
    constexpr int curve_a = 0;
    constexpr int curve_b = 7;
    constexpr double minimum_mean_coverage = 0.50;

    const int bound = toyec::Curve::ceil_root(p, 5);
    double coverage_sum = 0.0;
    double minimum_coverage = 1.0;
    double maximum_coverage = 0.0;
    int empty_models = 0;
    int models = 0;

    for (int u = 1; u < p; ++u) {
        const int u2 = toyec::mod(static_cast<std::int64_t>(u) * u, p);
        const int u6 = toyec::mod_power(u2, 3, p);
        const int b_u = toyec::mod(static_cast<std::int64_t>(curve_b) * u6, p);
        const toyec::Curve curve(p, curve_a, b_u);
        const auto reachable = curve.reachable_generic(curve.repeated_slots(5, bound));
        const double coverage = static_cast<double>(toyec::count_ones(reachable)) /
                                static_cast<double>(curve.size());

        coverage_sum += coverage;
        minimum_coverage = std::min(minimum_coverage, coverage);
        maximum_coverage = std::max(maximum_coverage, coverage);
        if (coverage == 0.0) ++empty_models;
        ++models;
    }

    const double mean_coverage = coverage_sum / static_cast<double>(models);
    std::cout << std::fixed << std::setprecision(6)
              << "CANDIDATE=s5_dilation_coverage\n"
              << "FIELD_PRIME=" << p << "\n"
              << "ARITY=5\n"
              << "X_BOUND=" << bound << "\n"
              << "DILATION_MODELS=" << models << "\n"
              << "MEAN_COVERAGE=" << mean_coverage << "\n"
              << "MIN_COVERAGE=" << minimum_coverage << "\n"
              << "MAX_COVERAGE=" << maximum_coverage << "\n"
              << "ZERO_COVERAGE_MODELS=" << empty_models << "\n";

    if (empty_models == 0 && mean_coverage >= minimum_mean_coverage) {
        std::cout << "CANDIDATE_RESULT=TOY_SCREEN_PASS\n"
                  << "CANDIDATE_REASON=All tested dilations had nonzero five-sum coverage and the mean crossed the declared 0.50 toy threshold.\n";
    } else {
        std::cout << "CANDIDATE_RESULT=TOY_SCREEN_FAIL\n"
                  << "CANDIDATE_REASON=At least one dilation had zero coverage or the mean was below the declared 0.50 toy threshold.\n";
    }
    std::cout << "LIMITATION=Finite-field toy coverage only; this is not the asymptotic dilation theorem or a secp256k1 result.\n";
    return 0;
}
