module
public import Def.Erdos138.ZMod2.Nat.Nat
@[expose] public section


noncomputable def Erdos138.combinedMSequence (S : Finset ℕ) (n : ℕ) : Fin 2 :=
  (ZMod.finEquiv 2).symm (∑ p ∈ S, binaryMSequence p n)

