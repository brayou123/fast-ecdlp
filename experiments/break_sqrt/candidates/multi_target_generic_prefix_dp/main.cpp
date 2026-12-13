#include "toy_ec.hpp"

#include <cstdint>
#include <functional>
#include <iostream>
#include <vector>

int main() {
    constexpr int p = 251;
    constexpr int arity = 5;
    const int bound = toyec::Curve::ceil_root(p, arity);

    const toyec::Curve curve(p, 0, 7);
    const auto factor_base = curve.factor_base(bound);
    const int group_size = curve.size();
    const auto slots = curve.repeated_slots(arity, bound);

    // One generic prefix-DP pass yields counts for every nonzero target.
    const auto reused_counts = curve.generic_count_sums(slots);

    // Independent recursive enumeration audits the exact L109 genericity rule.
    std::vector<std::uint64_t> direct_counts(static_cast<std::size_t>(group_size), 0);
    std::function<void(int, int)> visit = [&](int next_slot, int partial_sum) {
        if (next_slot == arity) {
            if (partial_sum != 0) ++direct_counts[static_cast<std::size_t>(partial_sum)];
            return;
        }
        for (const int factor : factor_base) {
            if (partial_sum == 0) continue;
            if (curve.point(partial_sum).x == curve.point(factor).x) continue;
            visit(next_slot + 1, curve.add_index(partial_sum, factor));
        }
    };

    for (const int first : factor_base) visit(1, first);

    bool exact_match = true;
    int covered_targets = 0;
    std::uint64_t total_generic_tuples = 0;
    for (int target = 1; target < group_size; ++target) {
        const auto direct = direct_counts[static_cast<std::size_t>(target)];
        const auto reused = reused_counts[static_cast<std::size_t>(target)];
        if (direct != reused) exact_match = false;
        if (direct != 0) ++covered_targets;
        total_generic_tuples += direct;
    }

    std::cout << "CANDIDATE=multi_target_generic_prefix_dp\n"
              << "FIELD_PRIME=" << p << "\n"
              << "ARITY=" << arity << "\n"
              << "X_BOUND=" << bound << "\n"
              << "FACTOR_BASE_SIZE=" << factor_base.size() << "\n"
              << "GROUP_SIZE=" << group_size << "\n"
              << "COVERED_TARGETS=" << covered_targets << "\n"
              << "TOTAL_GENERIC_TUPLES=" << total_generic_tuples << "\n";

    if (exact_match) {
        std::cout << "CANDIDATE_RESULT=CONTROL_PASS\n"
                  << "CANDIDATE_REASON=One reusable prefix-DP pass reproduces every direct five-fold generic target count exactly.\n";
    } else {
        std::cout << "CANDIDATE_RESULT=CONTROL_FAIL\n"
                  << "CANDIDATE_REASON=At least one target count differs between reusable prefix-DP and independent generic tuple enumeration.\n";
    }
    std::cout << "LIMITATION=This validates exact multi-target counting on a toy curve; it does not implement the p^o(1) L132 counter or improve the asymptotic exponent by itself.\n";
    return 0;
}
