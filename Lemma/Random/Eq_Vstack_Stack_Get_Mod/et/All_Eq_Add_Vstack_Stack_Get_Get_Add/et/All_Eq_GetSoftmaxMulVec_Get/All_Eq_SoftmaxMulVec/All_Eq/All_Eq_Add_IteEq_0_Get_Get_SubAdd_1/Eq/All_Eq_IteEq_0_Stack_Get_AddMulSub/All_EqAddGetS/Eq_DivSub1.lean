import Def.Function.Function
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.Analysis.SpecialFunctions.Exponential
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Instance.GetElem.FunctionNat.Nat.Type.Fun_True
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.Probability.Process.HiddenMarkovSequence
import Instance.Probability.Rv
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Syntax.Data.List
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Syntax.Term.Prob_Brace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import Def.Probability.SymbolicProbability
import Syntax.Probability.Probability.LiftRV
import Def.Probability.JointRv
import Def.Macro.MacroMTerm.ArraySyntax
import Syntax.Term.Prob_Joint
import Syntax.Term.Prob_CondJointS
import Syntax.Term.Prob_Cond_AndEqS
import Syntax.Term.Prob_AndEqS
import Syntax.Term.Prob_CondAndSEqS
import Syntax.Term.Prob_CondAndEqS
open Matrix List MeasureTheory
open scoped Matrix ENNReal.ToRealCoe


private lemma div_lt_ceil
  [NeZero (P : ℕ)]
  {T K : ℕ}
-- given
  (h_K : K = (T + P - 1) / P)
  (t : Fin T) :
-- imply
  (t : ℕ) / P < K := by
-- proof
  refine (Nat.div_lt_iff_lt_mul (NeZero.pos P)).2 (Nat.lt_of_lt_of_le t.isLt ?_)
  rw [h_K]
  have h_r : (T + P - 1) % P < P := Nat.mod_lt _ (NeZero.pos P)
  have h_eq : P * ((T + P - 1) / P) + (T + P - 1) % P = T + P - 1 :=
    Nat.div_add_mod _ _
  have h_TP : 1 ≤ T + P :=
    Nat.succ_le_of_lt (Nat.add_pos_right _ (NeZero.pos P))
  apply Nat.le_of_add_le_add_right
  calc
    _ = T + P - 1 + 1 := (Nat.sub_add_cancel h_TP).symm
    _ = P * ((T + P - 1) / P) + (T + P - 1) % P + 1 :=
      congrArg (· + 1) h_eq.symm
    _ = P * ((T + P - 1) / P) + ((T + P - 1) % P + 1) :=
      Nat.add_assoc _ _ _
    _ ≤ P * ((T + P - 1) / P) + P :=
      Nat.add_le_add_left (Nat.succ_le_of_lt h_r) _
    _ = (T + P - 1) / P * P + P := by
      rw [mul_comm]

private lemma div_lt_of_lt_mul
  [NeZero (D_G : ℕ)]
  {P : ℕ}
-- given
  (i : Fin (P * D_G)) :
-- imply
  (i : ℕ) / D_G < P := by
-- proof
  refine (Nat.div_lt_iff_lt_mul (NeZero.pos D_G)).2 ?_
  simpa [mul_comm] using i.isLt

private lemma patch_index_lt
  [NeZero (P : ℕ)] [NeZero (D_G : ℕ)]
  {T K : ℕ}
  {k : Fin K}
-- given
  (h_K : K = (T + P - 1) / P)
  (h_k : (k : ℕ) ≠ 0)
  (i : Fin (P * D_G)) :
-- imply
  ((k : ℕ) - 1) * P + (i : ℕ) / D_G < T := by
-- proof
  have h_div : (i : ℕ) / D_G < P := div_lt_of_lt_mul i
  have h_KP : K * P ≤ T + P - 1 := by
    rw [h_K]
    exact Nat.div_mul_le_self _ _
  have h_kP : ((k : ℕ) + 1) * P ≤ K * P :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt k.isLt)
  have h_bound : (k : ℕ) * P + P ≤ T + P - 1 := by
    have : ((k : ℕ) + 1) * P = (k : ℕ) * P + P := Nat.succ_mul _ _
    exact this ▸ Nat.le_trans h_kP h_KP
  have h_kT : (k : ℕ) * P < T := by
    have h_Tpos : 0 < T := by
      have h_Kpos : 0 < K := Nat.zero_lt_of_lt k.isLt
      have : 0 < K * P := Nat.mul_pos h_Kpos (NeZero.pos P)
      have : K * P ≤ T + P - 1 := h_KP
      omega
    omega
  have h_sub : ((k : ℕ) - 1) * P = (k : ℕ) * P - P := by
    rw [Nat.sub_mul, Nat.one_mul]
  refine Nat.lt_trans ?_ h_kT
  rw [h_sub]
  have : (k : ℕ) * P - P + (i : ℕ) / D_G < (k : ℕ) * P - P + P :=
    Nat.add_lt_add_left h_div _
  have h_P : P ≤ (k : ℕ) * P := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h_k)
  have : (k : ℕ) * P - P + P = (k : ℕ) * P := Nat.sub_add_cancel h_P
  omega

@[local instance]
private lemma slice_length
  {P D_G : ℕ}
-- given
  (p : Fin P) :
-- imply
  Fact (Slice.length ⟨(((p : ℕ) * D_G : ℕ) : ℤ), (((p : ℕ) * D_G + D_G : ℕ) : ℤ), 1⟩ (P * D_G) = D_G) := by
-- proof
  constructor
  rw [LengthSlice.eq.SubMin]
  have h : (p.val + 1) * D_G ≤ P * D_G := Nat.mul_le_mul_right _ p.isLt
  rw [Nat.succ_mul] at h
  omega

private lemma prev_patch_lt
  [NeZero (P : ℕ)] [NeZero (D_G : ℕ)]
  {T K : ℕ}
-- given
  (h_K : K = (T + P - 1) / P)
  (k : Fin (K - 1))
  (i : Fin (P * D_G)) :
-- imply
  (k : ℕ) * P + (i : ℕ) / D_G < T := by
-- proof
  simpa using patch_index_lt (k := ⟨k + 1, by omega⟩) h_K (by simp) i

/--
[MEGABYTE](https://arxiv.org/pdf/2305.07185.pdf#page=3) groups bytes into patches.
Each global input row contains the preceding patch in row-major order, with a
learned padding vector in the first row. Within each patch, the local model adds
a shifted byte embedding to the projected global output. The softmax gives the
conditional probability of the observed byte given all earlier bytes.
-/
@[path]
private lemma main
  [NeZero (T : ℕ)] [NeZero (P : ℕ)] [NeZero (D_G : ℕ)]
  [MeasurableSpace Ω]
  {K V D_L : ℕ} [CountableMeasure (Fin V)]
  {π : Measure Ω} {x : ℕ → Ω → Fin V} [IsProbabilityMeasure π] [∀ t : ℕ, SinglePSpace π (x[t], x[:t])]
  {«\sf{x}» : ℕ → Fin V}
  {«E^{global-embed}» : ℝ ^ (V × D_G)}
  {«E^{pos}» «h^{embed}» : ℝ ^ (T × D_G)}
  {«E^{global-pad}» : Fin (P * D_G) → ℝ}
  {«E^{local-embed}» : ℝ ^ (V × D_L)}
  {«E^{local-pad}» : Fin D_L → ℝ}
  {«w^{GL}» : ℝ ^ (D_G × D_L)}
  {«h^{global-in}» «h^{global-out}» : ℝ ^ (K × P * D_G)}
  {«h^{local-in}» «h^{local-out}» : Fin K → ℝ ^ (P × D_L)}
  {«transformer^{global}» : ℝ ^ (K × P * D_G) → ℝ ^ (K × P * D_G)}
  {«transformer^{local}» : ℝ ^ (P × D_L) → ℝ ^ (P × D_L)}
-- given
  (h_K : K = (T + P - 1) / P)
  (h_e : ∀ t : Fin T, «h^{embed}»[t] = «E^{global-embed}»[«\sf{x}»[(t : ℕ)]] + «E^{pos}»[t])
  (h_global_in_def : ∀ k : Fin K,
    «h^{global-in}»[k] =
      if h_k : (k : ℕ) = 0 then «E^{global-pad}»
      else [i < P * D_G] («h^{embed}»[((k : ℕ) - 1) * P + (i : ℕ) / D_G]'(patch_index_lt h_K h_k i))[(i : ℕ) % D_G]'(Nat.mod_lt _ (NeZero.pos _)))
  (h_g : «h^{global-out}» = «transformer^{global}» «h^{global-in}»)
  (h_local_in_def : ∀ (k : Fin K) (p : Fin P),
    «h^{local-in}»[k][p] =
      («h^{global-out}»[k][(p * D_G : ℕ):(p * D_G + D_G : ℕ)] : Fin D_G → ℝ) ᵥ* «w^{GL}» + if (p : ℕ) = 0 then «E^{local-pad}» else «E^{local-embed}»[«\sf{x}»[(k : ℕ) * P + p - 1]])
  (h_l : ∀ k : Fin K, «h^{local-out}»[k] = «transformer^{local}» «h^{local-in}»[k])
  (h_π : ∀ (k : Fin K) (p : Fin P),
    ([«\sf{a}» < V] (ℙ[π](x[(k : ℕ) * P + p] = «\sf{a}» | x[:(k * P + p : ℕ)] = «\sf{x}»[:(k * P + p : ℕ)]) : ℝ)) =
      («E^{local-embed}» *ᵥ «h^{local-out}»[k][p]).softmax) :
-- imply
  have : Fact (1 + (K - 1) = K) := ⟨by have := Nat.zero_lt_of_lt (div_lt_ceil h_K (0 : Fin T)); omega⟩
  have : Fact (1 + (P - 1) = P) := ⟨by have := NeZero.pos P; omega⟩
  («h^{global-in}» =
    (Matrix.vstack («E^{global-pad}» : Fin 1 → Fin (P * D_G) → ℝ)
      ([k < K - 1] [i < P * D_G]
        («h^{embed}»[k * P + (i : ℕ) / D_G]'(prev_patch_lt h_K k i))[(i : ℕ) % D_G]'(Nat.mod_lt _ (NeZero.pos _))) : ℝ ^ (K × P * D_G))) ∧
  (∀ k : Fin K,
    «h^{local-in}»[k] =
      ([p < P] («h^{global-out}»[k][(p * D_G : ℕ):(p * D_G + D_G : ℕ)] : Fin D_G → ℝ) : ℝ ^ (P × D_G)) * «w^{GL}» +
      (Matrix.vstack («E^{local-pad}» : Fin 1 → Fin D_L → ℝ)
        ([p < P - 1] «E^{local-embed}»[«\sf{x}»[(k : ℕ) * P + p]]) : ℝ ^ (P × D_L))) ∧
  (∀ t : Fin T,
    (ℙ[π](x[(t : ℕ)] = «\sf{x}»[(t : ℕ)] | x[:(t : ℕ)] = «\sf{x}»[:(t : ℕ)]) : ℝ) =
      («E^{local-embed}» *ᵥ («h^{local-out}»[(t : ℕ) / P]'(div_lt_ceil h_K t))[(t : ℕ) % P]'(Nat.mod_lt _ (NeZero.pos _))).softmax[«\sf{x}»[(t : ℕ)]]) := by
-- proof
  intro hK hP
  rw [h_g] at h_local_in_def ⊢
  refine ⟨?_, ?_, ?_⟩
  ·
    have he : «h^{embed}» = [t < T] («E^{global-embed}»[«\sf{x}»[(t : ℕ)]] + «E^{pos}»[t]) := by ext t; exact congrFun (h_e t) _
    rw [he] at h_global_in_def ⊢
    ext k i
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hK.out]
    have h := congrFun (h_global_in_def k) i
    simp only [GetElem.getElem] at h
    rw [h]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs <;> first | rfl | omega
  ·
    intro k
    ext p a
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hP.out]
    have h := congrFun (h_local_in_def k p) a
    simp only [GetElem.getElem] at h ⊢
    rw [h]
    simp only [Matrix.add_apply, Pi.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.vstack, Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
      Equiv.refl_symm, Equiv.refl_apply]
    split_ifs <;> first | rfl | omega | (rw [Nat.add_sub_assoc (by omega : 1 ≤ p.val)]; rfl)
  ·
    intro t
    have hl : «h^{local-out}» = fun k => «transformer^{local}» «h^{local-in}»[k] := funext h_l
    rw [hl] at h_π ⊢
    have h :=
      congrFun
        (h_π ⟨(t : ℕ) / P, div_lt_ceil h_K t⟩ ⟨(t : ℕ) % P, Nat.mod_lt _ (NeZero.pos _)⟩)
        «\sf{x}»[(t : ℕ)]
    have h_t : (t : ℕ) / P * P + (t : ℕ) % P = t := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod t P
    let prob (s : ℕ) (a : Fin V) : ℝ := ℙ[π](x[s] = a | x[:s] = «\sf{x}»[:s])
    change prob ((t : ℕ) / P * P + (t : ℕ) % P) «\sf{x}»[(t : ℕ)] = _ at h
    rwa [h_t] at h


-- created on 2023-06-04
-- updated on 2026-12-24
