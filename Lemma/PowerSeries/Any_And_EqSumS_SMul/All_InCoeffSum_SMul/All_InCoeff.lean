import Mathlib
import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt


/--
[PowerSeries_exists_sum_smul_eq_of_forall_coeff_mem](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_PowerSeries_exists_sum_smul_eq_of_forall_coeff_mem.lean)
-/
@[path]
private lemma main
  [Field L]
  {K₀ : Subfield L}
  {n : ℕ}
  {g : Fin n → PowerSeries L}
  {d : Fin n → L}
-- given
  (h₀ : ∀ (i : Fin n) (m : ℕ), g[i].coeff m ∈ K₀)
  (h : ∀ m : ℕ, (∑ i : Fin n, d[i] • g[i]).coeff m ∈ K₀) :
-- imply
  ∃ c' : Fin n → L, (∀ i, c' i ∈ K₀) ∧ ∑ i : Fin n, c' i • g[i] = ∑ i : Fin n, d[i] • g[i] := by
-- proof
  classical
  let ι : K₀ →ₗ[K₀] L := (Algebra.linearMap K₀ L)
  have hι : Function.Injective ι := fun x y h => Subtype.ext (by simpa [ι] using h)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective ι (LinearMap.ker_eq_bot.mpr hι)
  have hπι : ∀ z : K₀, π (z : L) = z := fun z => by
    have := congrArg (fun f => f z) hπ
    simp [ι] at this
    exact this
  refine ⟨fun i => (π d[i] : L), fun i => (π d[i]).2, ?_⟩
  ext m
  simp only [map_sum, map_smul, smul_eq_mul]
  have hm := h m
  simp only [map_sum, map_smul, smul_eq_mul] at hm
  have key : (π (∑ i : Fin n, d[i] * g[i].coeff m) : L) = ∑ i : Fin n, (π d[i] : L) * g[i].coeff m := by
    rw [map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have : d[i] * g[i].coeff m = ((⟨g[i].coeff m, h₀ i m⟩ : K₀) : K₀) • d[i] := by
      rw [Subfield.smul_def]; exact mul_comm _ _
    rw [this, map_smul]
    rw [show (((⟨g[i].coeff m, h₀ i m⟩ : K₀) • π d[i] : K₀) : L) = g[i].coeff m * (π d[i] : L) from rfl]
    exact mul_comm _ _
  rw [← key, hπι ⟨_, hm⟩]


-- created on 2026-10-05
-- updated on 2026-12-17
