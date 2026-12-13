#include "toy_ec.hpp"

#include <array>
#include <iomanip>
#include <iostream>

int main() {
    constexpr int p = 251;
    constexpr int balanced_bound = 4;
    constexpr std::array<int, 5> unequal_bounds{2, 3, 4, 5, 9};
    constexpr std::array<int, 12> dilation_samples{1, 2, 3, 5, 7, 11, 17, 23, 31, 47, 71, 101};
    constexpr double required_relative_gain = 0.10;

    double balanced_sum = 0.0;
    double unequal_sum = 0.0;
    int model_count = 0;
    int unequal_wins = 0;

    for (const int u : dilation_samples) {
        const int u2 = toyec::mod(static_cast<std::int64_t>(u) * u, p);
        const int u6 = toyec::mod_power(u2, 3, p);
        const int b_u = toyec::mod(7LL * u6, p);
        const toyec::Curve curve(p, 0, b_u);

        const auto balanced = curve.reachable_generic(curve.repeated_slots(5, balanced_bound));
        std::vector<std::vector<int>> unequal_slots;
        for (const int bound : unequal_bounds) unequal_slots.push_back(curve.factor_base(bound));
        const auto unequal = curve.reachable_generic(unequal_slots);

        const double balanced_coverage = static_cast<double>(toyec::count_ones(balanced)) /
                                         static_cast<double>(curve.size());
        const double unequal_coverage = static_cast<double>(toyec::count_ones(unequal)) /
                                        static_cast<double>(curve.size());
        balanced_sum += balanced_coverage;
        unequal_sum += unequal_coverage;
        if (unequal_coverage > balanced_coverage) ++unequal_wins;
        ++model_count;
    }

    const double balanced_mean = balanced_sum / static_cast<double>(model_count);
    const double unequal_mean = unequal_sum / static_cast<double>(model_count);
    const double relative_gain = balanced_mean == 0.0
                                     ? 0.0
                                     : (unequal_mean - balanced_mean) / balanced_mean;

    std::cout << std::fixed << std::setprecision(6)
              << "CANDIDATE=unequal_factor_base\n"
              << "FIELD_PRIME=" << p << "\n"
              << "BALANCED_BOUNDS=4,4,4,4,4 PRODUCT=1024\n"
              << "UNEQUAL_BOUNDS=2,3,4,5,9 PRODUCT=1080\n"
              << "MODELS=" << model_count << "\n"
              << "BALANCED_MEAN_COVERAGE=" << balanced_mean << "\n"
              << "UNEQUAL_MEAN_COVERAGE=" << unequal_mean << "\n"
              << "RELATIVE_GAIN=" << relative_gain << "\n"
              << "MODELS_WON=" << unequal_wins << "\n";

    if (relative_gain >= required_relative_gain) {
        std::cout << "CANDIDATE_RESULT=TOY_SCREEN_PASS\n"
                  << "CANDIDATE_REASON=The anisotropic box improved mean toy coverage by at least 10 percent at a similar product of coordinate bounds.\n";
    } else if (relative_gain <= 0.0) {
        std::cout << "CANDIDATE_RESULT=TOY_SCREEN_FAIL\n"
                  << "CANDIDATE_REASON=The tested anisotropic box did not improve mean toy coverage over the balanced box.\n";
    } else {
        std::cout << "CANDIDATE_RESULT=INCONCLUSIVE\n"
                  << "CANDIDATE_REASON=There was a positive but sub-threshold coverage gain; more primes and bound profiles are required.\n";
    }
    std::cout << "LIMITATION=This only compares finite toy coverage; no exponent or asymptotic advantage is established.\n";
    return 0;
}
