import Def.FunctionFin_Real.Matrix_Fin_Real.FunctionFinS.FunctionFinS
import Theorem.GetElem.EqGet.Fin.FunctionFin


/-- The \((v_t, u_s)\) entry of a rotary matrix: \(\sin\theta_t\) on the diagonal \(t = s\), else \(0\). -/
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
  θ.rotaryOn u v v[t] u[s] = if t = s then θ[t].sin else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [Matrix.of_apply]
  simp only [GetElem.fin]
  refine Eq.trans (Finset.sum_eq_single t ?_ ?_) ?_
  ·
    intro r _ hne
    have htu : v[t] ≠ u[r] := (huv r t).symm
    have htv : v[t] ≠ v[r] := fun h => hne (h_v h).symm
    simp only [GetElem.fin] at htu htv
    simp [htu, htv]
  ·
    intro h
    exact absurd (Finset.mem_univ t) h
  ·
    have htu : v[t] ≠ u[t] := (huv t t).symm
    have hcol : u[s] ≠ v[t] := huv s t
    simp only [GetElem.fin] at htu hcol
    if hts : t = s then
      subst hts
      simp [htu, hcol]
    else
      have hsu : u[s] ≠ u[t] := fun h => hts (h_u h).symm
      simp only [GetElem.fin] at hsu
      simp [hts, htu, hcol, hsu]


-- created on 2026-12-11
