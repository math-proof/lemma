import Def.FunctionFin.Fin
import Mathlib.Basic.Real.Basic
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Initialize.Tactic.Attr.Basic


/-- The indices below the threshold form a prefix ending at the first maximum of the adjusted scores. -/
@[path]
private lemma main
  [NeZero (m : ℕ)]
  {n i : ℕ}
  {d : Fin m → ℤ}
  {f : ℕ → Fin m → ℝ}
-- given
  (h₀ : ∀ i j : Fin m, j < i → d[j] < d[i])
  (h₁ : ∀ j : Fin m, d[j] ∈ Set.Ico 0 (n : ℤ))
  (h₂ : ∃ j : Fin m, d[j] < i) :
-- imply
  let v := fun k : Fin m =>
    (d[k] : ℝ) - (i : ℝ) - (n : ℝ) * (if d[k] ≥ i then (1 : ℝ) else 0)
  (∑ j ∈ Finset.univ.filter (fun j : Fin m => d[j] < i), f i j) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ v.finArgmax.val), f i j := by
-- proof
  intro v
  let x := v
  let M := x.finArgmax
  have hM : ∀ j, x j ≤ x M := by
    have hm : M ∈ Finset.univ.filter fun k => ∀ j, x j ≤ x k := Finset.min'_mem _ _
    apply (Finset.mem_filter.mp hm).2
  have hbound (k : Fin m) : 0 ≤ (d[k] : ℝ) ∧ (d[k] : ℝ) < n := by
    exact_mod_cast Set.mem_Ico.mp (h₁ k)
  have hlt : d[M] < i := by
    obtain ⟨k, hk⟩ := h₂
    by_contra! h
    specialize hM k
    simp only [x, v, ite_eq_left h, ite_eq_right hk.not_ge, mul_zero, mul_one] at hM
    linarith [(hbound k).1, (hbound M).2]
  have hd : StrictMono d := fun _ _ h => h₀ _ _ h
  apply Finset.sum_congr
  ·
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.le_def]
    constructor
    ·
      intro hj
      by_contra! h
      specialize hM j
      simp only [x, v, ite_eq_right hj.not_ge, ite_eq_right hlt.not_ge, mul_zero,
        sub_zero, sub_le_sub_iff_right] at hM
      apply (hd h).not_ge
      exact_mod_cast hM
    ·
      intro h
      apply lt_of_le_of_lt _ hlt
      apply hd.monotone h
  ·
    intros
    rfl


-- created on 2022-04-30
-- updated on 2026-12-21
