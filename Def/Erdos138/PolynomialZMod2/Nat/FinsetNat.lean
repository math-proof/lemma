module
public import Def.Erdos138.UnitsBinaryGaloisField.Nat
@[expose] public section


noncomputable def Erdos138.combinedMinpoly (S : Finset ℕ) (d : ℕ) : Polynomial (ZMod 2) :=
  ∏ p ∈ S, minpoly (ZMod 2)
    ((primitiveBinaryUnit p : BinaryGaloisField p) ^ d)

