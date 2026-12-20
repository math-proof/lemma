module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.SphericalBuilding.RefinementDimJumps
open GLnBuilding


/--
[CompleteFlag.IsStrictFlag.finrank_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/RefinementDimJumps.lean)
-/
@[path]
private lemma main
  [Field k]
  {n : ℕ}
  {σ : CompleteFlag k n}
  {j : Fin n}
-- given
  (h : σ.IsStrictFlag) :
-- imply
  Module.finrank k ↥(σ.spaces ⟨j.val + 1, by omega⟩) = Module.finrank k ↥(σ.spaces ⟨j.val, by omega⟩) + 1 := by
-- proof
  rw [h ⟨j.val + 1, by omega⟩, h ⟨j.val, by omega⟩]

/--
[schreierCell_eq_sup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/RefinementDimJumps.lean)
-/
@[simp]
private lemma schreierCell_eq_sup_eq
  [Field k]
  {n : ℕ}
  {σ τ : CompleteFlag k n}
  {i j : Fin (n + 1)}
-- given
  (h : i.val > 0) :
-- imply
  schreierCell σ τ i h j = σ.spaces ⟨i.val - 1, by omega⟩ ⊔ σ.spaces i ⊓ τ.spaces j := by
-- proof
  apply GLnBuilding.schreierCell_eq_sup σ τ i h j

/--
[schreierCell_finrank_step](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/RefinementDimJumps.lean)
-/
@[simp]
private lemma schreierCell_finrank_step_eq
  [Field k]
  {n : ℕ}
  {σ τ : CompleteFlag k n}
  {i : Fin (n + 1)}
  {j : Fin n}
-- given
  (h₀ : τ.IsStrictFlag)
  (h₁ : i.val > 0) :
-- imply
  Module.finrank k ↥(schreierCell σ τ i h₁ ⟨j.val + 1, by omega⟩) ≤ Module.finrank k ↥(schreierCell σ τ i h₁ ⟨j.val, by omega⟩) + 1 := by
-- proof
  apply GLnBuilding.schreierCell_finrank_step σ τ h₀ i h₁ j

/--
[schreierCell_row_total](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/RefinementDimJumps.lean)
-/
@[simp]
private lemma schreierCell_row_total_eq
  [Field k]
  {n : ℕ}
  {σ τ : CompleteFlag k n}
  {i : Fin (n + 1)}
-- given
  (h₀ : σ.IsStrictFlag)
  (h₁ : i.val > 0) :
-- imply
  Module.finrank k ↥(schreierCell σ τ i h₁ ⟨n, Nat.lt_succ_of_le le_rfl⟩) = Module.finrank k ↥(schreierCell σ τ i h₁ ⟨0, Nat.zero_lt_succ n⟩) + 1 := by
-- proof
  apply GLnBuilding.schreierCell_row_total σ τ h₀ i h₁


-- created on 2026-10-23
-- updated on 2026-12-20
