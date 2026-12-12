module
public import Initialize.Tactic.Attr.Basic
public import Def.RingTheory.GradedAlgebra.MultigradedBetti
open MetaMathlibExt


/--
[MultigradedFreeResolution.baseChangedDegreePiece_finite](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/GradedAlgebra/MultigradedBaseChangedDegreePieceFinite.lean)
-/
@[path]
private lemma main
  {K M : Type u} [Field K] [AddCommGroup M] [Module K M]
  {n i : ℕ} [Module (MvPolynomial (Fin n) K) M]
  {ι : ℕ → Type u} [Finite (ι i)]
  {g : MultigradedPolynomialModule K n M}
  {C : CategoryTheory.ProjectiveResolution (ModuleCat.of (MvPolynomial (Fin n) K) M)}
  {r : MultigradedFreeResolution K n M g C ι}
  {α : Fin n →₀ Int} :
-- imply
  Module.Finite K ↥(baseChangedDegreePiece (K := K) (n := n) (M := M)
    g C ι r i α) := by
-- proof
  let : Module K ↥(C.complex.X i) :=
    Module.compHom _ (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)
  let : Algebra (MvPolynomial (Fin n) K) K := zeroEval.toAlgebra
  have hfin : { y : ↥((baseChangedComplex C).X i) |
    ∃ j : ι i, (r.termFree i).degree j = α ∧
      y = (r.termFree i).basis.baseChange K j }.Finite := by
    apply Set.Finite.subset
      (Set.finite_range (fun j : ι i => (r.termFree i).basis.baseChange K j))
    intro y hy
    obtain ⟨j, _, rfl⟩ := hy
    exact Set.mem_range_self j
  have h := Module.Finite.span_of_finite K hfin
  rwa [show baseChangedDegreePiece (K := K) (n := n) (M := M)
    g C ι r i α =
    Submodule.span K { y : ↥((baseChangedComplex C).X i) |
      ∃ j : ι i, (r.termFree i).degree j = α ∧
        y = (r.termFree i).basis.baseChange K j } from rfl]


-- created on 2026-10-20
-- updated on 2026-12-12
