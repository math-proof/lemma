module
public import Instance.v1.Atlas.AlgebraicGeometryI.code.Lec2ProjectiveSpace
@[expose] public section


/-- A function `f : U → k` on an open subset `U ⊆ P^n` is *regular* (Lecture 2, Def 4) if locally
on the affine cone it can be written as a ratio `p/q` of polynomials with `q` non-vanishing. -/
def Formalization.ProjectiveSpace.IsRegular {k : Type*} [Field k] {n : ℕ}
    (U : Set (ProjectiveSpace k n)) (f : ↥U → k) : Prop :=
  ∀ (v : PuncturedAffineSpace k n) (_ : ProjectiveSpace.π k n v ∈ U),
    ∃ (p q : MvPolynomial (Fin (n + 1)) k),
      ∃ V : Set (Fin (n + 1) → k),
        @IsOpen _ zariskiTopologyAffine V ∧
        (v : Fin (n + 1) → k) ∈ V ∧
        ∀ w ∈ V, (hw : w ≠ 0) →
          ∀ (hmem : ProjectiveSpace.π k n ⟨w, hw⟩ ∈ U),
            MvPolynomial.eval w q ≠ 0 ∧
            f ⟨ProjectiveSpace.π k n ⟨w, hw⟩, hmem⟩ =
              MvPolynomial.eval w p / MvPolynomial.eval w q
