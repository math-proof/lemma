module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheoryMathlib.Part6
open HodgeMathlib


public abbrev HodgeMathlib.IsElliptic.symbol_injective
  {n : ℕ}
  {L : ∀ {k : ℕ}, DiffForm n (k + 1) → DiffForm n (k + 1)}
  {ξ : Fin n → ℝ}
  {k : ℕ}
-- given
  (hL : IsElliptic (n := n) L)
  (hξ : ξ ≠ 0) :
-- imply
  Function.Injective (principalSymbolDiffForm hL.order hL.coeff ξ (k := k)) :=
-- proof
  (hL.elliptic ξ hξ).injective

public abbrev HodgeMathlib.hodge_decomposition_three_way
  {n : ℕ}
  {cod : Codifferential n}
  {k : ℕ}
  {α : DiffForm n (k + 1)}
-- given
  (h_green : Nonempty (HasGreenOperatorDecomp (n := n) (fun α => laplacian cod α))) :
-- imply
  ∃ (h : DiffForm n (k + 1)) (β : DiffForm n k) (γ : DiffForm n (k + 2)), IsHarmonic cod h ∧ α = h + dForm β + cod.dstar γ := by
-- proof
  obtain ⟨gd⟩ := h_green
  refine ⟨gd.H α, cod.dstar (gd.G α), dForm (gd.G α), ?_, ?_⟩
  · exact gd.H_maps_to_ker α
  ·
    have hLG : dForm (cod.dstar (gd.G α)) + cod.dstar (dForm (gd.G α)) = α + -gd.H α :=
      gd.LG_eq α
    rw [add_assoc, hLG]
    abel

public abbrev HodgeMathlib.isSmoothForm_sub
  {n k : ℕ}
  {a b : DiffForm n k}
-- given
  (ha : IsSmoothForm a)
  (hb : IsSmoothForm b) :
-- imply
  IsSmoothForm (a - b) :=
-- proof
  ha.sub hb

public abbrev HodgeMathlib.elliptic_regularity
  {n : ℕ}
  [sob : HasSobolevSpaces n]
  {k : ℕ}
  {ξ : DiffForm n (k + 1)}
  {s : ℕ}
-- given
  (L : ∀ {k : ℕ}, DiffForm n (k + 1) → DiffForm n (k + 1))
  (param : HasParametrix (n := n) L)
  (P_preserves_smooth : ∀ {k : ℕ} (β : DiffForm n (k + 1)), IsSmoothForm β → IsSmoothForm (param.P β))
  (S_left_maps_sobolev_to_smooth : ∀ (s : ℕ) {k : ℕ} (α : DiffForm n (k + 1)), sob.IsSobolevRegular s α → IsSmoothForm (param.S_left α))
  (hξ_sob : sob.IsSobolevRegular s ξ)
  (hLξ_smooth : IsSmoothForm (L ξ)) :
-- imply
  IsSmoothForm ξ := by
-- proof
  have hid := param.PL_eq ξ
  have hP_smooth := P_preserves_smooth (L ξ) hLξ_smooth
  have hS_smooth := S_left_maps_sobolev_to_smooth s ξ hξ_sob
  have h_eq : ξ = param.P (L ξ) - param.S_left ξ := by
    rw [hid]; simp [sub_eq_add_neg, add_assoc, add_neg_cancel]
  rw [h_eq]
  exact HodgeMathlib.isSmoothForm_sub hP_smooth hS_smooth


/--
[IsElliptic.symbol_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheoryMathlib.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {L : ∀ {k : ℕ}, DiffForm n (k + 1) → DiffForm n (k + 1)}
  {ξ : Fin n → ℝ}
  {k : ℕ}
-- given
  (hL : IsElliptic (n := n) L)
  (hξ : ξ ≠ 0) :
-- imply
  Function.Injective (principalSymbolDiffForm hL.order hL.coeff ξ (k := k)) :=
-- proof
  HodgeMathlib.IsElliptic.symbol_injective hL hξ

/--
[hodge_decomposition_three_way](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheoryMathlib.lean)
-/
@[path]
private lemma hodge_decomposition_three_way
  {n k : ℕ}
  {c : Codifferential n}
  {α : DiffForm n (k + 1)}
-- given
  (h_green : Nonempty (HasGreenOperatorDecomp (n := n) (fun α => laplacian c α))) :
-- imply
  ∃ (h : DiffForm n (k + 1)) (β : DiffForm n k) (γ : DiffForm n (k + 2)), IsHarmonic c h ∧ α = h + dForm β + c.dstar γ :=
-- proof
  HodgeMathlib.hodge_decomposition_three_way h_green

/--
[isSmoothForm_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheoryMathlib.lean)
-/
@[path]
private lemma isSmoothForm_sub
  {n k : ℕ}
  {a b : DiffForm n k}
-- given
  (ha : IsSmoothForm a)
  (hb : IsSmoothForm b) :
-- imply
  IsSmoothForm (a - b) :=
-- proof
  HodgeMathlib.isSmoothForm_sub ha hb

/--
[elliptic_regularity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheoryMathlib.lean)
-/
@[path]
private lemma elliptic_regularity
  {n k s : ℕ} [sob : HasSobolevSpaces n]
  {ξ : DiffForm n (k + 1)}
-- given
  (L : ∀ {k : ℕ}, DiffForm n (k + 1) → DiffForm n (k + 1))
  (param : HasParametrix (n := n) L)
  (P_preserves_smooth : ∀ {k : ℕ} (β : DiffForm n (k + 1)), IsSmoothForm β → IsSmoothForm (param.P β))
  (S_left_maps_sobolev_to_smooth : ∀ (s : ℕ) {k : ℕ} (α : DiffForm n (k + 1)), sob.IsSobolevRegular s α → IsSmoothForm (param.S_left α))
  (h : sob.IsSobolevRegular s ξ)
  (hLξ_smooth : IsSmoothForm (L ξ)) :
-- imply
  IsSmoothForm ξ :=
-- proof
  HodgeMathlib.elliptic_regularity L param P_preserves_smooth
    S_left_maps_sobolev_to_smooth h hLξ_smooth


-- created on 2026-10-23
-- updated on 2026-12-13
