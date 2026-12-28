module
public import Class.v1.Atlas.TensorCategories.code.FrobeniusPerron
@[expose] public section


namespace CategoryTheory

/-- The rank-one fusion ring trivially has the Perron-Frobenius property since all
matrices and eigenvectors are one-by-one. -/
instance : FusionRing.HasPerronFrobeniusProperty (Fin 1) where
  pfEigenvec := fun M hM => by
    refine ⟨M 0 0, fun _ => 1, hM 0 0, fun _ => one_pos, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one]
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp
  pfUnique := fun M _ r₁ r₂ v w hv hv_eig hw hw_eig => by
    refine ⟨w 0 / v 0, fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [div_mul_cancel₀]
    exact ne_of_gt (hv 0)

end CategoryTheory
