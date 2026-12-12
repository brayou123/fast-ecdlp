import ECDLPv2.L132_Final
import ECDLPv2.L115_Look

/-!
Focused audit of the actual m=5 count path.

The short branch is printed separately because its leaves are `Zc` values
stored in a finite lookup table. The long branch is the real residue engine.
The two branches must not be conflated in concrete benchmarks.
-/

#print axioms ECDLP.L132.countingRate_all
#print axioms ECDLP.L132.cntOra_spec
#print axioms ECDLP.L132.cntBr_spec
#print axioms ECDLP.L132.cc_spec
#print axioms ECDLP.L115.cntTop_out
#print axioms ECDLP.L109.count_eq_Zc
#print axioms ECDLP.L109.engine_value_mod_real
#print axioms ECDLP.L109.real_residue

#print axioms ECDLP.L115.tabCnt
#print axioms ECDLP.L115.lookCnt
#print axioms ECDLP.L115.lookCnt_spec

namespace ECDLP.L156

/-- For m=5 (`r=4`), every good query whose prime modulus has at most
40 bits is below the lookup cutoff. The `cntBr` call therefore takes the
short table branch, not the long residue-engine branch. -/
theorem m5_40bit_queries_are_short
    (x : ECDLP.Inst) (τ : List Bool)
    (hg : ECDLP.L70.Good 5 x τ)
    (hpSize : Nat.size x.1 ≤ 40) :
    (ECDLP.L65.redInp x τ).len < ECDLP.L85B.T1 4 := by
  have hlen := ECDLP.L92.len_red_ub 4 x τ hg
  have hcut : 466 ≤ ECDLP.L85B.T1 4 := by
    calc
      466 = ECDLP.L92.T0of 4 := by norm_num [ECDLP.L92.T0of]
      _ ≤ ECDLP.L85B.T1 4 := by
        unfold ECDLP.L85B.T1
        exact le_max_left _ _
  calc
    (ECDLP.L65.redInp x τ).len
        ≤ 6 * Nat.size x.1 + 3 * (4 + 1) + 1 := hlen
    _ ≤ 6 * 40 + 3 * 5 + 1 := by omega
    _ = 256 := by norm_num
    _ < ECDLP.L85B.T1 4 := by omega

end ECDLP.L156

#print axioms ECDLP.L156.m5_40bit_queries_are_short
