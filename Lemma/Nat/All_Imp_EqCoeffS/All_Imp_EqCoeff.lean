import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[WittVector_add_coeff_eq_of_forall_coeff_eq_zero](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_WittVector_add_coeff_eq_of_forall_coeff_eq_zero.lean)
-/
@[path]
private lemma main
  {S : Type u} [CommRing S]
  {p : ℕ} [Fact p.Prime]
  {x y : WittVector p S}
  {r : ℕ}
-- given
  (h₀ : ∀ i : ℕ, i < r → x.coeff i = 0) :
-- imply
  ∀ i : ℕ, i < r → (x + y).coeff i = y.coeff i := by
-- proof
  intro i hi
  have hker : WittVector.truncate r x = 0 := (WittVector.mem_ker_truncate r x).2 h₀
  have h := congrArg (fun t : TruncatedWittVector p r S => t.coeff ⟨i, hi⟩) (map_add (WittVector.truncate r) x y)
  simp only [hker, zero_add, WittVector.coeff_truncate] at h
  exact h


-- created on 2026-10-05
-- updated on 2026-12-31
