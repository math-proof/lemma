module
public import Def.Erdos138.UnitsBinaryGaloisField.Nat
@[expose] public section


noncomputable def Erdos138.binaryMSequence (p : ℕ) (n : ℕ) : ZMod 2 :=
  (Algebra.trace (ZMod 2) (BinaryGaloisField p))
    ((primitiveBinaryUnit p : BinaryGaloisField p) ^ n)

