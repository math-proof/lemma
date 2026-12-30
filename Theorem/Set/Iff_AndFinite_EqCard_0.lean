module
import all Def.Analysis.Section_3_6
public import Def.Analysis.Section_3_6
open Chapter3


public theorem Chapter3.SetTheory.Set.empty_iff_card_eq_zero [SetTheory] {X : Chapter3.Set} :
  X = ∅ ↔ X.finite ∧ X.card = 0 := by
  constructor
  ·
    rintro rfl
    have h : (∅ : Chapter3.Set).has_card 0 := by
      have he : Fin 0 = ∅ := by
        ext x
        simp
      rw [has_card, he]
    have hf : (∅ : Chapter3.Set).finite := ⟨0, h⟩
    refine ⟨hf, ?_⟩
    rw [card, dite_eq_left hf]
    exact card_uniq hf.choose_spec h
  ·
    rintro ⟨hf, hc⟩
    rw [card, dite_eq_left hf] at hc
    have h := hf.choose_spec
    rw [hc, has_card_iff] at h
    obtain ⟨f, _⟩ := h
    by_contra hn
    obtain ⟨x, hx⟩ := nonempty_def hn
    exact Nat.not_lt_zero _ (Fin.toNat_lt (f ⟨x, hx⟩))
