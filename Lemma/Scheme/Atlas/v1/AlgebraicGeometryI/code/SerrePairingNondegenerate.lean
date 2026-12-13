module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.SerrePairingNondegenerate.Part2
open SerrePairingNondegenerate


/--
[SerrePairingData.serrePairing_mk](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerrePairingNondegenerate.lean)
-/
@[path]
private lemma main
  [Field k]
  {D : SerrePairingData k}
  {f : D.K} :
-- imply
  D.serrePairing (Submodule.Quotient.mk f) = D.residuePairing f :=
-- proof
  rfl

/--
[SerrePairingData.pairing_nondegenerate_right](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerrePairingNondegenerate.lean)
-/
@[path]
private lemma pairing_nondegenerate_right
  [Field k]
  {D : SerrePairingData k}
  {ω : D.H0dual}
-- given
  (h : ∀ ξ : D.H1, (D.serrePairing ξ) ω = 0) :
-- imply
  ω = 0 := by
-- proof
  apply D.residue_separating ω
  intro f
  have := h (Submodule.Quotient.mk f)
  rwa [main] at this

/--
[PerfectSerrePairingData.pairing_nondegenerate_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerrePairingNondegenerate.lean)
-/
@[path]
private lemma pairing_nondegenerate_left
  [Field k]
  {D : PerfectSerrePairingData k}
  {ξ : D.toSerrePairingData.H1}
-- given
  (h : ∀ ω : D.H0dual, (D.toSerrePairingData.serrePairing ξ) ω = 0) :
-- imply
  ξ = 0 := by
-- proof
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply D.residue_separating_left
  intro ω
  have := h ω
  rwa [main (D := D.toSerrePairingData)] at this

/--
[PerfectSerrePairingData.pairing_perfect](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerrePairingNondegenerate.lean)
-/
@[path]
private lemma pairing_perfect
  [Field k]
  {D : PerfectSerrePairingData k} :
-- imply
  (∀ ω : D.H0dual, (∀ ξ : D.toSerrePairingData.H1,
    (D.toSerrePairingData.serrePairing ξ) ω = 0) → ω = 0) ∧
  (∀ ξ : D.toSerrePairingData.H1, (∀ ω : D.H0dual,
    (D.toSerrePairingData.serrePairing ξ) ω = 0) → ξ = 0) :=
-- proof
  ⟨fun ω h => pairing_nondegenerate_right (D := D.toSerrePairingData) (ω := ω) h,
    fun ξ h => pairing_nondegenerate_left (D := D) (ξ := ξ) h⟩


-- created on 2026-10-23
-- updated on 2026-12-13
