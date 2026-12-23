import Syntax.Order.Sup
import Syntax.Order.ExprWithLimits
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f g : ℕ → ℝ}
  {n : ℕ}
-- given
  (h : 0 < n) :
-- imply
  Maxima (Finset.range n : Set ℕ) (fun i => max (f i) (g i))
    = max (Maxima (Finset.range n : Set ℕ) f) (Maxima (Finset.range n : Set ℕ) g) := by
-- proof
  simp only [Maxima]
  have hS : (Finset.range n : Set ℕ).Nonempty := ⟨0, by simpa using h⟩
  have hfin : (Finset.range n : Set ℕ).Finite := Set.toFinite _
  have hA : (sup[z | z ∈ (Finset.range n : Set ℕ)] f z < ∞) := hfin.image f |>.bddAbove
  have hB : (sup[z | z ∈ (Finset.range n : Set ℕ)] g z < ∞) := hfin.image g |>.bddAbove
  have hC : (sup[z | z ∈ (Finset.range n : Set ℕ)] max (f z) (g z) < ∞) :=
    hfin.image _ |>.bddAbove
  apply le_antisymm
  ·
    apply csSup_le (hS.image _)
    rintro z ⟨i, hi, rfl⟩
    apply max_le_max (le_csSup hA (Set.mem_image_of_mem f hi)) (le_csSup hB (Set.mem_image_of_mem g hi))
  ·
    apply max_le
    ·
      apply csSup_le (hS.image f)
      rintro z ⟨i, hi, rfl⟩
      apply le_trans (le_max_left _ _) (le_csSup hC (Set.mem_image_of_mem _ hi))
    ·
      apply csSup_le (hS.image g)
      rintro z ⟨i, hi, rfl⟩
      apply le_trans (le_max_right _ _) (le_csSup hC (Set.mem_image_of_mem _ hi))


-- created on 2023-04-23
