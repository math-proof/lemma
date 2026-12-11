import Def.FunctionFin_Real.Matrix_Fin_Real.FunctionFinS.FunctionFinS
import Theorem.GetElem.EqGet.Fin.FunctionFin


/-- The \((u_t, v_s)\) entry of a rotary matrix: \(-\sin\theta_t\) on the diagonal \(t = s\), else \(0\). -/
@[path]
private lemma main
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (h_u : u.Injective)
  (h_v : v.Injective)
  (huv : ∀ t s : Fin d, u[t] ≠ v[s])
  (θ : Fin d → ℝ)
  (t s : Fin d) :
-- imply
  θ.rotaryOn u v u[t] v[s] = if t = s then -θ[t].sin else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [Matrix.of_apply]
  simp only [GetElem.fin]
  refine Eq.trans (Finset.sum_eq_single t ?_ ?_) ?_
  ·
    intro r _ hne
    have htu : u[t] ≠ u[r] := fun h => hne (h_u h).symm
    have htv : u[t] ≠ v[r] := huv t r
    simp only [GetElem.fin] at htu htv
    simp [htu, htv]
  ·
    intro h
    exact absurd (Finset.mem_univ t) h
  ·
    have htu : u[t] ≠ v[t] := huv t t
    have hcol : v[s] ≠ u[t] := (huv t s).symm
    simp only [GetElem.fin] at htu hcol
    if hts : t = s then
      subst hts
      simp [htu, hcol]
    else
      have hsv : v[s] ≠ v[t] := fun h => hts (h_v h).symm
      simp only [GetElem.fin] at hsv
      simp [hts, htu, hcol, hsv]


-- created on 2026-12-11
