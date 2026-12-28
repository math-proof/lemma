module
public import Structure.SkewYoungTableau.FunctionProdFin_Nat.All_ImpNotIn_SkewYoungDiagramLamMuEqEntry_0
@[expose] public section


namespace SkewYoungTableau

section

variable (N : ℕ) [NeZero N]
variable {R : Type*} [CommRing R]
variable {N : ℕ} [NeZero N] {lam mu : NPartition N}

/-- Coercion to function -/
instance : CoeFun (SkewYoungTableau lam mu) (fun _ => Fin N × ℕ → Fin N) := ⟨entry⟩

end

end SkewYoungTableau
