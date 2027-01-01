import Mathlib
import Initialize.Tactic.Attr.Basic
import Lean.Elab.Tactic.Omega


/--
[exists_add_eq_of_image_sub_eq_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Additive/SymmetricBasis.lean)
-/
@[path]
private lemma main
  {A : Finset ℕ} {a : ℕ}
-- given
  (h_symm : A.image (fun x => a - x) = A)
  (h_adm : ∀ m : ℕ, m ≤ a → ∃ x ∈ A, ∃ y ∈ A, x + y = m) :
-- imply
  ∀ m : ℕ, m ≤ 2 * a → ∃ x ∈ A, ∃ y ∈ A, x + y = m := by
-- proof
  intro m hm
  if h : m ≤ a then exact h_adm m h
  else
    have hlt : a < m := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := h_adm (2 * a - m) (by omega)
    refine ⟨a - x, ?_, a - y, ?_, by omega⟩
    · have h' : a - x ∈ A.image (fun z => a - z) := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rwa [h_symm] at h'
    · have h' : a - y ∈ A.image (fun z => a - z) := Finset.mem_image.mpr ⟨y, hy, rfl⟩
      rwa [h_symm] at h'


-- created on 2026-10-20
-- updated on 2027-01-01
