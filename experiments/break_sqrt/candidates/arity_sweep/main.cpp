#include "toy_ec.hpp"

#include <iomanip>
#include <iostream>

int main() {
    constexpr int p = 251;
    constexpr int curve_b = 7;
    constexpr double minimum_coverage = 0.50;

    bool any_candidate_passed = false;
    std::cout << std::fixed << std::setprecision(6)
              << "CANDIDATE=arity_sweep\n"
              << "FIELD_PRIME=" << p << "\n";

    for (int arity = 4; arity <= 8; ++arity) {
        const int bound = toyec::Curve::ceil_root(p, arity);
        const toyec::Curve curve(p, 0, curve_b);
        const auto reachable = curve.reachable_generic(curve.repeated_slots(arity, bound));
        const double coverage = static_cast<double>(toyec::count_ones(reachable)) /
                                static_cast<double>(curve.size());
        const bool passed = coverage >= minimum_coverage;
        any_candidate_passed = any_candidate_passed || (arity >= 5 && passed);

        std::cout << "ARITY=" << arity
                  << " X_BOUND=" << bound
                  << " FACTOR_BASE_SIZE=" << curve.factor_base(bound).size()
                  << " COVERAGE=" << coverage
                  << " SCREEN=" << (passed ? "PASS" : "FAIL") << "\n";
    }

    if (any_candidate_passed) {
        std::cout << "CANDIDATE_RESULT=TOY_SCREEN_PASS\n"
                  << "CANDIDATE_REASON=At least one arity m>=5 reached the declared 0.50 coverage threshold on the toy curve.\n";
    } else {
        std::cout << "CANDIDATE_RESULT=TOY_SCREEN_FAIL\n"
                  << "CANDIDATE_REASON=No tested arity m>=5 reached the declared 0.50 coverage threshold.\n";
    }
    std::cout << "LIMITATION=Coverage is measured by exhaustive toy sumsets; no p^(2/m) runtime bound is inferred.\n";
    return 0;
}
