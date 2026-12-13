# Break-Sqrt Candidate Laboratory

This directory is an experiment runner, not a claim that a square-root barrier has already been broken.

## Design rule

Each candidate is an isolated directory with exactly two entry points:

- `build.sh`: compile only that candidate.
- `run.sh`: execute only that candidate and print a machine-readable result.

`run_all.sh` visits every candidate directory in lexical order. A failed build, crash, rejected toy hypothesis, or malformed report is written to its own log and the loop continues. The final report is emitted as `summary.md` and `summary.tsv`.

The C++ candidates do not use Python for the mathematical work. They compile with `g++ -std=c++20 -O3` on the GitHub runner. The elliptic-curve code in `common/toy_ec.hpp` is deliberately limited to small prime fields so exhaustive finite tests are cheap and auditable.

## Candidate status semantics

| Status | Meaning |
|---|---|
| `SCREEN_PASSED` | The candidate passed its explicitly declared finite toy gate. This is not an asymptotic theorem. |
| `SCREEN_REJECTED` | The candidate failed its finite toy gate. This is not a proof that the general idea is impossible. |
| `INCONCLUSIVE` | The measured signal is between the declared pass/reject thresholds. |
| `BUILD_FAILED` | The implementation did not compile. This is not a mathematical counterexample. |
| `RUNTIME_FAILED` | The candidate process crashed or returned nonzero. This is not a mathematical counterexample. |
| `INVALID_REPORT` | The code did not follow the candidate output protocol. |

A toy-screen rejection never cancels the remaining candidates. A build failure never gets misreported as a rejected mathematical idea.

## Initial candidate batch

1. `s5_dilation_coverage`: exhaustive five-fold factor-base coverage on every nonzero dilation of `y^2 = x^3 + 7u^6` over `F_251`.
2. `arity_sweep`: exact sumset coverage for arities 4 through 8, with `B = ceil(p^(1/m))`.
3. `unequal_factor_base`: compare a balanced five-slot box with an anisotropic five-slot box of nearly equal bound product.
4. `multi_target_generic_prefix_dp`: build one generic prefix-DP pass for all targets, audited against independent direct tuple enumeration. This is a correctness/control candidate, not a sub-square-root claim.
5. `sparse_wiedemann`: recover five right-hand sides from a six-sparse unit-lower-triangular matrix using Krylov/Wiedemann, then verify every solution against the original matrix.

## Add another idea

Create `candidates/<new_id>/main.cpp`, `build.sh`, and `run.sh`. The C++ program must print:

```text
CANDIDATE=<stable_id>
CANDIDATE_RESULT=TOY_SCREEN_PASS|TOY_SCREEN_FAIL|INCONCLUSIVE|CONTROL_PASS|CONTROL_FAIL
CANDIDATE_REASON=<one-line explanation>
LIMITATION=<what the experiment does not establish>
```

The runner discovers new candidate directories automatically. A candidate should state its complexity model and what observation would falsify it in its own README before it is treated as a serious sub-square-root proposal.

## What this laboratory does not do

- It does not infer a complexity exponent from a few small primes.
- It does not treat faster C++ code as a reduction in the mathematical exponent.
- It does not treat an unimplemented oracle, solver, or analytic coverage assumption as executable.
- It does not run the Lean contract. `semaev5-contract.yml` is a separate workflow for that independent check.
