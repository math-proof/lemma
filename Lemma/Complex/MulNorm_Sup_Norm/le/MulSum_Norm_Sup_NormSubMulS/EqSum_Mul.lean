import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt


/--
[Pencil_norm_dotProduct_mul_sup_le](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Pencil_norm_dotProduct_mul_sup_le.lean)
-/
@[path]
private lemma main
  {r : ℕ}
  {a v w : Fin r → ℂ}
-- given
  (h : ∑ i : Fin r, a[i] * v[i] = 0) :
-- imply
  ‖∑ i : Fin r, a[i] * w[i]‖ * (⨆ i : Fin r, ‖v[i]‖) ≤
    (∑ i : Fin r, ‖a[i]‖) * ⨆ p : Fin r × Fin r, ‖v[p.1] * w[p.2] - v[p.2] * w[p.1]‖ := by
-- proof
  obtain hr | hr := isEmpty_or_nonempty (Fin r)
  · simp
  set S := ⨆ p : Fin r × Fin r, ‖v[p.1] * w[p.2] - v[p.2] * w[p.1]‖ with hS_def
  have hS : ∀ p : Fin r × Fin r, ‖v[p.1] * w[p.2] - v[p.2] * w[p.1]‖ ≤ S := fun p ↦
    le_ciSup (Finite.bddAbove_range fun p : Fin r × Fin r ↦ ‖v[p.1] * w[p.2] - v[p.2] * w[p.1]‖) p
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : Fin r ↦ ‖v[i]‖
  have hsup : (⨆ i : Fin r, ‖v[i]‖) = ‖v[i₀]‖ :=
    le_antisymm (ciSup_le hi₀) (le_ciSup (Finite.bddAbove_range fun i : Fin r ↦ ‖v[i]‖) i₀)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS (i₀, i₀))
  have ha0 : 0 ≤ ∑ i : Fin r, ‖a[i]‖ := Finset.sum_nonneg fun (i : Fin r) _ ↦ norm_nonneg _
  rw [hsup]
  if h0 : v[i₀] = 0 then
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg ha0 hS0
  else
    have key : v[i₀] * ∑ i : Fin r, a[i] * w[i] =
        ∑ i : Fin r, a[i] * (v[i₀] * w[i] - v[i] * w[i₀]) := by
      have h' : ∑ i : Fin r, a[i] * (v[i₀] * w[i] - v[i] * w[i₀]) =
          v[i₀] * ∑ i : Fin r, a[i] * w[i] - w[i₀] * ∑ i : Fin r, a[i] * v[i] := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun (i : Fin r) _ ↦ by ring
      rw [h', h, mul_zero, sub_zero]
    calc
      _ = ‖v[i₀] * ∑ i : Fin r, a[i] * w[i]‖ := by rw [norm_mul, mul_comm]
      _ = ‖∑ i : Fin r, a[i] * (v[i₀] * w[i] - v[i] * w[i₀])‖ := by rw [key]
      _ ≤ ∑ i : Fin r, ‖a[i] * (v[i₀] * w[i] - v[i] * w[i₀])‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin r, ‖a[i]‖ * S := Finset.sum_le_sum fun (i : Fin r) _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hS (i₀, i)) (norm_nonneg _)
      _ = (∑ i : Fin r, ‖a[i]‖) * S := by rw [Finset.sum_mul]


-- created on 2026-10-05
-- updated on 2026-12-20
