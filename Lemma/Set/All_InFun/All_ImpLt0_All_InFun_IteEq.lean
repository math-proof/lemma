import Initialize.Tactic.Attr.Basic
open Matrix


@[path]
private lemma main
  {n : ℕ}
  {s : Set (Fin (n + 1) → α)}
-- given
  (h : ∀ j : Fin (n + 1), 0 < j → ∀ x ∈ s, (fun a => if a = j then x 0 else if a = 0 then x j else x a) ∈ s) :
-- imply
  ∀ i j : Fin (n + 1), ∀ x ∈ s, (fun a => x (Equiv.swap i j a)) ∈ s := by
-- proof
  have T : ∀ j : Fin (n + 1), ∀ x ∈ s, (fun a => x (Equiv.swap 0 j a)) ∈ s := by
    intro j x hx
    if hj : j = 0 then
      subst hj
      simpa using hx
    else
      have := h j (Fin.pos_iff_ne_zero.mpr hj) x hx
      convert this using 1
      funext a
      rw [Equiv.swap_apply_def]
      by_cases h1 : a = 0 <;> by_cases h2 : a = j <;> simp_all
  intro i j x hx
  if hij : i = j then
    subst hij
    simpa using hx
  else
    if hi0 : i = 0 then
      subst hi0
      exact T j x hx
    else
      if hj0 : j = 0 then
        subst hj0
        rw [Equiv.swap_comm]
        exact T i x hx
      else
        rw [← Equiv.swap_mul_swap_mul_swap hj0 (Ne.symm hij), Equiv.swap_comm j 0]
        exact T i _ (T j _ (T i x hx))


-- created on 2026-12-27
