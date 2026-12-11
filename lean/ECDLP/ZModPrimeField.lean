import Mathlib.Algebra.Field.ZMod

namespace ECDLP

/--
A single shared `CommRing` instance for prime residue fields.

Affine point types remember the `CommRing` instance as a parameter.  Keeping
this instance named and shared prevents L35, L109, L46, and L148 from
constructing extensionally equal but non-definitional point carriers.
-/
instance (priority := 2000) zmodCommRingOfPrime
    (p : ℕ) [Fact p.Prime] : CommRing (ZMod p) :=
  (inferInstance : Field (ZMod p)).toCommRing

end ECDLP
