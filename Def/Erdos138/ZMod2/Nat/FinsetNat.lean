module
public import Def.Erdos138.ZMod2.Nat.Nat
@[expose] public section


noncomputable def Erdos138.combinedZSequence (S : Finset ℕ) (n : ℕ) : ZMod 2 :=
  ∑ p ∈ S, binaryMSequence p n

