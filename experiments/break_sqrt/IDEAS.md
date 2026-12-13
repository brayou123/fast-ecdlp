# Candidate queue: routes worth trying against the square-root exponent

The order below is a research queue. A proposal is not accepted merely because its toy test passes; it must end with an explicit end-to-end operation count below `p^(1/2-o(1))`, including relation collection, oracle cost, rank/generation probability, and linear algebra.

## Implemented finite-field probes

| ID | Structural idea | Current probe | Falsification signal |
|---|---|---|---|
| `s5_dilation_coverage` | Five-point Semaev factor-base decomposition averaged over isomorphic dilations, including the `A=0` curve family. | Exhaustive five-sum coverage on all `u != 0` over `F_251`. | Zero-coverage dilations or mean coverage below the declared toy gate. |
| `arity_sweep` | Increase relation arity `m`; a successful `m`-factor oracle could move the target relation-collection exponent from `2/5` toward `2/m`. | Exact sumsets for `m=4,...,8` with `B=ceil(p^(1/m))`. | No tested `m>=5` reaches the declared coverage gate. |
| `unequal_factor_base` | Use different x-coordinate cutoffs in the five factor slots rather than a symmetric box. | Compare products `4^5=1024` and `2*3*4*5*9=1080` across sample dilations. | No coverage gain over the balanced box at nearly equal product. |
| `multi_target_generic_prefix_dp` | Compute the generic prefix-count distribution once for all targets, instead of recomputing a separate decomposition search for each target. | Exact all-target generic count identity against independent recursive five-fold enumeration. | Any target count disagrees. Even a pass is only an algebraic control, not an exponent improvement. |
| `sparse_wiedemann` | Use a black-box Krylov solver for the sparse relation matrix and reuse it for five right-hand sides. | Five solutions on a 6-sparse toy matrix, all checked by direct multiplication and against forward substitution. | Any incorrect solution, failed verification, or repeated random-vector failure. The current lower-triangular test is only a correctness control. |

## Next algebraic candidates

### 5. Frobenius-orbit compression over extension fields

Work over `F_(p^2)` or a small extension, partition candidate x-coordinates into Frobenius orbits, and express a relation together with its conjugate. The hoped-for gain is fewer independent factor slots or a smaller resultant degree after eliminating conjugate variables.

**Gate:** derive an exact orbit-to-base-field relation map; enumerate all orbits on small fields; compare the number and degree of independent constraints against the uncompressed system. Reject the route if conjugation doubles the equations without reducing the free-variable count.

### 6. Quadratic-twist paired factor bases

Generate one relation from the curve and one from its quadratic twist, then test whether the paired equations share a low-degree elimination variable or produce a denser relation family without doubling the factor-base cost.

**Gate:** prove the twist map and sign conventions exactly; exhaustive small-field tests must show a rank/coverage gain at fixed total factor-base cardinality. A mere increase in raw relation count is insufficient.

### 7. Bounded-root projection before the full Semaev join

Project the five-variable relation onto a low-degree polynomial in one or two coordinates, enumerate only bounded roots, and recover the remaining coordinates by exact group-law checks. The aim is to replace a full five-way search with a small root-list join.

**Gate:** account for the worst-case number of roots, not only random instances; compare the exact number of projected candidates with the full relation count; reject if the projection can have `p^c` roots for a fixed `c>0` on admissible inputs.

### 8. Mixed-arity / adaptive decomposition

Use relation templates of arities 3, 4, 5, and 6 in the same round. Small factor bases can serve as correction terms for difficult targets while larger arity handles the bulk. This may improve coverage without paying the full cost of the highest arity everywhere.

**Gate:** prove a uniform lower bound on accepted relation probability for every target class and charge the cost of dispatching among templates. Reject if any non-negligible target class falls back to a square-root search.

### 9. Character-sum-guided factor-base selection

Choose x-coordinate subsets using quadratic-character information for `x^3+7u^6`, rather than the interval `[0,B)`. Seek a deterministic or cheaply sampled subset with lower variance and better five-fold coverage at the same cardinality.

**Gate:** compare exact character-selected and interval bases over toy primes; then establish a uniform character-sum bound for the selected family. A finite empirical optimum alone is not a proof.

### 10. Structured sparse relation elimination

Exploit the fact that each accepted five-factor relation contributes at most five factor entries plus the planted diagonal. Use black-box Krylov/Wiedemann with verification, or block methods that reuse Krylov sequences for the constant number of right-hand sides. A first correctness probe now exists in `candidates/sparse_wiedemann`; the next gate is the actual planted relation matrix family, including adversarial sparse matrices and scaling in the factor-base dimension.

**Gate:** implement over prime fields and prime powers; verify every returned solution by multiplying the original matrix; measure operation counts as `f` scales; reject if the sequence length or restart count grows superlinearly in `f` on adversarial sparse matrices.

### 11. Multi-dilation relation pooling

Rather than treating each isomorphic curve model independently, pool relations from several dilations and keep a model tag on each factor. Seek a common linear relation space after transporting points back to the base curve.

**Gate:** prove that the transport preserves the discrete-log coefficients and that the pooled relation distribution still spans the required local lattice. Test exact rank and planted-log recovery on small curves.

### 12. Direct low-dimensional relation lattice

Skip a large factor-base incidence matrix if the five-factor relation vectors admit a projection to a fixed-dimensional module whose kernel already contains `(0,0,z,-1)`. The target is to reduce relation collection or avoid an `f x f` solve.

**Gate:** derive the projection and its kernel exactly; exhaustively compare projected and original relation lattices on small groups; reject if the projection loses the planted logarithm direction with non-negligible probability.

## Current anchor: Semaev-5 contract

`v2/lean/ECDLPv2/L157_Semaev5_AlgorithmContract.lean` is built by its own Actions workflow. It is a contract linking existing Lean theorems to executable components that are still missing. A green compile means the Lean module compiles; it does not mean that the full Semaev-5 implementation exists or that the `p^(2/5+o(1))` bound is proved end-to-end.
