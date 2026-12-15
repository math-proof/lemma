import Def.Data.Vector.Functions
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.FunctionFin_Real.Matrix_Fin_Real
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Theorem.Matrix.Eq_Mul.Type.Type.Function
import Lemma.Fin.CastAdd.ne.NatAdd
import Lemma.Fin.InjectiveNatAdd
import Instance.Analysis.SpecialFunctions.Trigonometric
open Fin Matrix


private lemma sum_trig
  [AddCommMonoid α]
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (h_u : u.Injective)
  (h_v : v.Injective)
  (c : β → α)
  (φ : Fin d → β)
  (a b : Fin d) :
-- imply
  (∑ t : Fin d, if u[a] = u[t] ∧ v[b] = v[t] then c φ[t] else 0) =
    if a = b then c φ[a] else 0 := by
-- proof
  if hab : a = b then
    subst hab
    rw [Finset.sum_eq_single a]
    ·
      simp
    ·
      intro t _ ht
      simp [(h_u.ne_iff).mpr ht.symm]
    ·
      intro h
      exact (h (Finset.mem_univ a)).elim
  else
    rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro h
    exact hab ((h_u h.1).trans (h_v h.2).symm)

private lemma block_uu
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (a b : Fin d) :
-- imply
  θ.rotaryOn (Fin.castAdd d) (Fin.natAdd d) (a.castAdd d) (b.castAdd d) =
    if a = b then θ.cos[a] else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [of_apply, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [GetElem.fin.comm θ, GetElem.fin.comm (Fin.castAdd d), GetElem.fin.comm (Fin.natAdd d)]
  rw [sum_trig (Fin.castAdd_injective d d) (Fin.castAdd_injective d d) Real.cos θ a b]
  have hz :
    (∑ t : Fin d, if (Fin.castAdd d)[a] = (Fin.castAdd d)[t] ∧ (Fin.castAdd d)[b] = (Fin.natAdd d)[t] then -θ[t].sin else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact CastAdd.ne.NatAdd b t hc.2
  rw [hz]
  have hz :
    (∑ t : Fin d, if (Fin.castAdd d)[a] = (Fin.natAdd d)[t] ∧ (Fin.castAdd d)[b] = (Fin.castAdd d)[t] then θ[t].sin else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact CastAdd.ne.NatAdd a t hc.1
  rw [hz]
  have hz :
    (∑ t : Fin d, if (Fin.castAdd d)[a] = (Fin.natAdd d)[t] ∧ (Fin.castAdd d)[b] = (Fin.natAdd d)[t] then θ[t].cos else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact CastAdd.ne.NatAdd a t hc.1
  rw [hz]
  simp [Function.cos, Cos.cos]

private lemma block_uv
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (a b : Fin d) :
-- imply
  θ.rotaryOn (Fin.castAdd d) (Fin.natAdd d) (a.castAdd d) (b.natAdd d) =
    if a = b then -θ.sin[a] else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [of_apply, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [GetElem.fin.comm θ, GetElem.fin.comm (Fin.castAdd d), GetElem.fin.comm (Fin.natAdd d)]
  have hz :
    (∑ t : Fin d, if (Fin.castAdd d)[a] = (Fin.castAdd d)[t] ∧ (Fin.natAdd d)[b] = (Fin.castAdd d)[t] then θ[t].cos else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact (CastAdd.ne.NatAdd t b).symm hc.2
  rw [hz]
  rw [sum_trig (Fin.castAdd_injective d d) (InjectiveNatAdd d) (fun x => -Real.sin x) θ a b]
  have hz :
    (∑ t : Fin d, if (Fin.castAdd d)[a] = (Fin.natAdd d)[t] ∧ (Fin.natAdd d)[b] = (Fin.castAdd d)[t] then θ[t].sin else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact CastAdd.ne.NatAdd a t hc.1
  rw [hz]
  have hz :
    (∑ t : Fin d, if (Fin.castAdd d)[a] = (Fin.natAdd d)[t] ∧ (Fin.natAdd d)[b] = (Fin.natAdd d)[t] then θ[t].cos else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact CastAdd.ne.NatAdd a t hc.1
  rw [hz]
  simp [Function.sin, Sin.sin]

private lemma block_vu
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (a b : Fin d) :
-- imply
  θ.rotaryOn (Fin.castAdd d) (Fin.natAdd d) (a.natAdd d) (b.castAdd d) =
    if a = b then θ.sin[a] else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [of_apply, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [GetElem.fin.comm θ, GetElem.fin.comm (Fin.castAdd d), GetElem.fin.comm (Fin.natAdd d)]
  have hz :
    (∑ t : Fin d, if (Fin.natAdd d)[a] = (Fin.castAdd d)[t] ∧ (Fin.castAdd d)[b] = (Fin.castAdd d)[t] then θ[t].cos else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact (CastAdd.ne.NatAdd t a).symm hc.1
  rw [hz]
  have hz :
    (∑ t : Fin d, if (Fin.natAdd d)[a] = (Fin.castAdd d)[t] ∧ (Fin.castAdd d)[b] = (Fin.natAdd d)[t] then -θ[t].sin else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact (CastAdd.ne.NatAdd t a).symm hc.1
  rw [hz]
  rw [sum_trig (InjectiveNatAdd d) (Fin.castAdd_injective d d) Real.sin θ a b]
  have hz :
    (∑ t : Fin d, if (Fin.natAdd d)[a] = (Fin.natAdd d)[t] ∧ (Fin.castAdd d)[b] = (Fin.natAdd d)[t] then θ[t].cos else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact CastAdd.ne.NatAdd b t hc.2
  rw [hz]
  simp [Function.sin, Sin.sin]

private lemma block_vv
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (a b : Fin d) :
-- imply
  θ.rotaryOn (Fin.castAdd d) (Fin.natAdd d) (a.natAdd d) (b.natAdd d) =
    if a = b then θ.cos[a] else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [of_apply, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [GetElem.fin.comm θ, GetElem.fin.comm (Fin.castAdd d), GetElem.fin.comm (Fin.natAdd d)]
  have hz :
    (∑ t : Fin d, if (Fin.natAdd d)[a] = (Fin.castAdd d)[t] ∧ (Fin.natAdd d)[b] = (Fin.castAdd d)[t] then θ[t].cos else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact (CastAdd.ne.NatAdd t a).symm hc.1
  rw [hz]
  have hz :
    (∑ t : Fin d, if (Fin.natAdd d)[a] = (Fin.castAdd d)[t] ∧ (Fin.natAdd d)[b] = (Fin.natAdd d)[t] then -θ[t].sin else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact (CastAdd.ne.NatAdd t a).symm hc.1
  rw [hz]
  have hz :
    (∑ t : Fin d, if (Fin.natAdd d)[a] = (Fin.natAdd d)[t] ∧ (Fin.natAdd d)[b] = (Fin.castAdd d)[t] then θ[t].sin else 0) =
      0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hc
    exact (CastAdd.ne.NatAdd t b).symm hc.2
  rw [hz]
  rw [sum_trig (InjectiveNatAdd d) (InjectiveNatAdd d) Real.cos θ a b]
  simp [Function.cos, Cos.cos]

@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ) :
-- imply
  θ.rotary =
    vstack (hstack (θ.cos • 1) (-θ.sin • 1)) (hstack (θ.sin • 1) (θ.cos • 1)) := by
-- proof
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  ·
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    ·
      simp only [Function.rotary]
      rw [block_uu θ a b]
      simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, vec_smul_apply, one_apply]
      by_cases h : a = b <;> simp [h]
    ·
      simp only [Function.rotary]
      rw [block_uv θ a b]
      simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, vec_smul_apply, one_apply]
      by_cases h : a = b <;> simp [h]
  ·
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    ·
      simp only [Function.rotary]
      rw [block_vu θ a b]
      simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, vec_smul_apply, one_apply]
      by_cases h : a = b <;> simp [h]
    ·
      simp only [Function.rotary]
      rw [block_vv θ a b]
      simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, vec_smul_apply, one_apply]
      by_cases h : a = b <;> simp [h]


-- created on 2026-11-28
-- updated on 2026-12-13
