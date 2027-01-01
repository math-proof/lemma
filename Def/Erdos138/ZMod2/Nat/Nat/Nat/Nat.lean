module
public import Def.Erdos138.UnitsBinaryGaloisField.Nat
@[expose] public section


noncomputable def Erdos138.componentDifference (p a d i : ℕ) : ZMod 2 :=
  (Algebra.trace (ZMod 2) (BinaryGaloisField p))
    (((primitiveBinaryUnit p : BinaryGaloisField p) ^ a *
      ((primitiveBinaryUnit p : BinaryGaloisField p) ^ d - 1)) *
      ((primitiveBinaryUnit p : BinaryGaloisField p) ^ d) ^ i)

