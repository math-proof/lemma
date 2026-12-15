import Def.Data.Tensor.Relu
import Def.Function.Type
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Instance.Data.Fin.Append
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.HDiv.Matrix.Matrix.Matrix
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.LinearAlgebra.Matrix.IsClose
import Instance.Transpose.FunctionFin.FunctionFin_FunctionFin1
import Initialize.Tactic.Attr.Basic
import Lemma.Fin.SumFilter.eq.Sum
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyStack_Ite_DivExp_Sum_0
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice
import Notation.Transpose
import Mathlib.Tactic.Linarith
import Syntax.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Set.Defs
open Matrix Hyperreal List Vector Fin
open scoped Matrix Transpose
set_option maxHeartbeats 800000


private lemma idx_bound
  [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n : ℕ} {i j : Fin n}
-- given
  (h : (i : ℤ) - (l : ℤ) < (j : ℤ)) (h' : (j : ℤ) < (i : ℤ) + (u : ℤ)) :
-- imply
  ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat < l ⊓ n + u ⊓ n - 1 := by
-- proof
  have h₀ : (i : ℤ) - (l : ℤ) < (j : ℤ) := h
  have h₁ : (j : ℤ) < (i : ℤ) + (u : ℤ) := h'
  have hi : (i : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
  have hj : (j : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  obtain hm | hm := Nat.le_total l n
  ·
    rw [inf_eq_left.mpr hm]
    obtain hu' | hu' := Nat.le_total u n
    ·
      rw [inf_eq_left.mpr hu']
      omega
    ·
      rw [inf_eq_right.mpr hu']
      omega
  ·
    rw [inf_eq_right.mpr hm]
    obtain hu' | hu' := Nat.le_total u n
    ·
      rw [inf_eq_left.mpr hu']
      omega
    ·
      rw [inf_eq_right.mpr hu']
      omega

private lemma fin_append_get_mk {m q j : ℕ}
-- given
  (a : Fin m → α) (b : Fin q → α) (h : j < m + q) (h' : j < m) :
-- imply
  (a ++ b) ⟨j, h⟩ = a ⟨j, h'⟩ := by
-- proof
  change Fin.append a b ⟨j, h⟩ = a ⟨j, h'⟩
  rw [← Fin.castAdd_castLT q ⟨j, h⟩ h', Fin.append_left]
  rfl

private lemma fin_append_get_right_mk {m q j : ℕ}
-- given
  (a : Fin m → α) (b : Fin q → α) (h : j < m + q) (h' : m ≤ j) :
-- imply
  (a ++ b) ⟨j, h⟩ = b ⟨j - m, by omega⟩ := by
-- proof
  change Fin.append a b ⟨j, h⟩ = b ⟨j - m, by omega⟩
  rw [← Fin.natAdd_subNat_cast (i := ⟨j, h⟩) h', Fin.append_right]
  rfl

private lemma cast_fun_apply {m m' : ℕ}
-- given
  (h : m = m')
  (f : Fin m → α) (x : Fin m') :
-- imply
  cast (congrArg (fun k => Fin k → α) h) f x = f[Fin.cast h.symm x] := by
-- proof
  subst h
  rfl

private lemma slice_exp_sum_eq {l u n : ℕ}
-- given
  (A : ℝ ^ [n, n]) (i : Fin n) :
-- imply
  (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum =
    ∑ t ∈ Finset.univ.filter
      (fun t : Fin n => ((i : ℤ) - (l : ℤ) < (t : ℤ) ∧ (t : ℤ) < (i : ℤ) + (u : ℤ))),
      Real.exp (A i t) := by
-- proof
  have hstart : (relu (i + 1 - l) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
    unfold relu
    obtain h | h := le_total (i.val + 1) l
    ·
      have h0 : i.val + 1 - l = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero]
      apply max_eq_right
      omega
    ·
      have hnat : ((i.val + 1 - l : ℕ) : ℤ) = ((i.val : ℤ) + 1 - (l : ℤ)) := by
        rw [Nat.cast_sub h]
        norm_num
      rw [hnat]
      apply max_eq_left
      omega
  have hstop : ((n : ℤ) ⊓ ((i : ℤ) + (u : ℤ))) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
    rw [Nat.cast_min, Nat.cast_add]
  have hs : (⟨relu (i + 1 - l), ((n : ℤ) ⊓ ((i : ℤ) + (u : ℤ))), 1⟩ : Slice) =
      ⟨((i.val + 1 - l : ℕ) : ℤ), ((n ⊓ (i.val + u) : ℕ) : ℤ), 1⟩ := by
    rw [hstart, hstop]
  have hsumsl := congrArg (fun s : Slice => (Function.exp (Function.getSliceFin A[i] s)).sum) hs
  rw [hsumsl]
  rw [Function.sum, finsum_eq_sum_of_fintype]
  simp only [Function.exp, Exp.exp]
  have hlen : Slice.length (⟨((i.val + 1 - l : ℕ) : ℤ), ((n ⊓ (i.val + u) : ℕ) : ℤ), 1⟩ : Slice) n =
      n ⊓ (i.val + u) - (i.val + 1 - l) := by
    simp only [LengthSlice.eq.SubMin]
    simp
  have hfilter :
    Finset.univ.filter (fun t : Fin n => ((i : ℤ) - (l : ℤ) < (t : ℤ) ∧ (t : ℤ) < (i : ℤ) + (u : ℤ))) =
      Finset.univ.filter (fun t : Fin n => ((i.val : ℤ) < (t.val : ℤ) + (l : ℤ) ∧ (t.val : ℤ) < (i.val : ℤ) + (u : ℤ))) := by
    congr 1
    funext t
    apply propext
    constructor <;> intro h <;> omega
  rw [hfilter, SumFilter.eq.Sum i l u (fun t => Real.exp (A i t))]
  apply Fintype.sum_equiv (finCongr hlen)
  intro x
  have hxlen : x.val < n ⊓ (i.val + u) - (i.val + 1 - l) := by
    simpa only [hlen] using x.isLt
  have hinf : n ⊓ (i.val + u) ⊓ n = n ⊓ (i.val + u) := by
    rw [inf_comm (a := n ⊓ (i.val + u)) (b := n), ← inf_assoc, inf_idem]
  have hx : x.val < n ⊓ (i.val + u) ⊓ n - (i.val + 1 - l) := by
    rwa [hinf]
  have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
    (m := n) (n := n ⊓ (i.val + u)) (j := (i.val + 1 - l))
    (i := (x : ℕ)) (α := ℝ) hx A[i]
  simp only [GetElem.getElem] at hslice ⊢
  rw [hslice]
  congr 1

set_option linter.unnecessarySeqFocus false in
private lemma scatter_get
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
  {z : ℝ ^ [n, l ⊓ n + u ⊓ n - 1]}
  {i j : Fin n} :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (n - u ⊓ n + u ⊓ n = n) := ⟨Nat.sub_add_cancel inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
      ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ (l ⊓ n + u ⊓ n - 1) = i) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
        ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
      ⟨((l ⊓ n - 1 - i : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
      congr 1 <;> omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩
      (l ⊓ n + u ⊓ n - 1) = (l ⊓ n - 1)) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hs : (⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
        omega
      rw [hs]
      simp only [LengthSlice.eq.SubMin]
      omega
  have : Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1,
      ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩
      (l ⊓ n + u ⊓ n - 1) = u ⊓ n) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
          ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
        ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1 <;> omega
      rw [hs]
      simp only [LengthSlice.eq.SubMin]
      omega
  have : ∀ i : Fin (u ⊓ n), Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1,
      ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ), 1⟩
      (l ⊓ n + u ⊓ n - 1) = (u ⊓ n - i)) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
        ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ), 1⟩ : Slice) =
      ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + u ⊓ n - 1 - i : ℕ) : ℤ), 1⟩ := by
      congr 1 <;> omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (i + (n - i) = n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - l ⊓ n),
      Fact (i + 1 + (l ⊓ n - 1) + (n - i - l ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - u ⊓ n),
      Fact (i + u ⊓ n + (n - i - u ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  have : ∀ i : Fin (u ⊓ n),
      Fact (i + n - u ⊓ n + (u ⊓ n - i) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  ((Matrix.vstack
        ([i < l ⊓ n]
          (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
        ([i < n - l ⊓ n]
          ((0 : Fin (i + 1) → ℝ) ++ ((z[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n]) + (Matrix.vstack
          ([i < n - u ⊓ n]
            ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
          ([i < u ⊓ n]
            ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((z[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n])) i j =
    if hb : ((i : ℤ) - (l : ℤ) < (j : ℤ) ∧ (j : ℤ) < (i : ℤ) + (u : ℤ)) then
      z[i] ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat, idx_bound hb.1 hb.2⟩
    else           0 := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le inf_le_right),
    CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel inf_le_right)]
  simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack,
    Matrix.of_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  have hn : 1 ≤ n := by have := j.isLt; omega
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hln1 : 1 ≤ l ⊓ n := le_inf hl1 hn
  have hu1 : 1 ≤ u ⊓ n := le_inf (Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)) hn
  have huh : u ⊓ n ≤ u := inf_le_left
  have hun : u ⊓ n ≤ n := inf_le_right
  have hzget (r : Fin n) (c : Fin (l ⊓ n + u ⊓ n - 1)) : z[r] c = z r c := rfl
  have hcast {p q : ℕ} (hp : p = q) (f : Fin p → ℝ) (j : Fin q) :
    (cast (congrArg (fun m => Fin m → ℝ) hp) f) j = f ⟨j, hp ▸ j.isLt⟩ := by
    subst hp
    rfl
  have hidx {m jj nn ii : ℕ} (h_i : ii < nn ⊓ m - jj) :
    Slice.indices ⟨(jj : ℤ), (nn : ℤ), 1⟩ m
      ⟨ii, by simpa only [LengthSlice.eq.SubMin] using h_i⟩ =
      ⟨jj + ii, by have := inf_le_right (a := nn) (b := m); omega⟩ :=
    Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun h_i (id : Fin m → Fin m)
  have hindices {m : ℕ} {s t : Slice} (hst : s = t) (i : Fin (s.length m)) :
    Slice.indices s m i = Slice.indices t m ⟨i.val, hst ▸ i.isLt⟩ := by
    subst hst
    rfl
  if hb : (i : ℤ) - (l : ℤ) < (j : ℤ) ∧ (j : ℤ) < (i : ℤ) + (u : ℤ) then
    rw [dite_eq_left hb]
    if hiA : i < l ⊓ n then
      rw [dite_eq_left hiA]
      rw [hcast (q := n) (hp := by omega)]
      if hji : j < i then
        rw [fin_append_get_mk (h' := hji)]
        if hiB : i < n - u ⊓ n then
          rw [dite_eq_left hiB]
          rw [hcast (q := n) (hp := by omega)]
          have hju : j < i + u ⊓ n := by
            obtain hu | hu := Nat.le_total u n
            ·
              rw [inf_eq_left.mpr hu]
              omega
            ·
              rw [inf_eq_right.mpr hu]
              omega
          rw [fin_append_get_mk (h' := hju), fin_append_get_mk (h' := hji)]
          simp only [_root_.add_zero, Pi.zero_apply, hzget]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
              ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 - i : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
            congr 1 <;> omega
          rw [hcast]
          ·
            unfold Function.getSliceFin
            rw [hindices hs]
            dsimp only
            rw [hidx (m := l ⊓ n + u ⊓ n - 1) (nn := l ⊓ n - 1)
              (jj := l ⊓ n - 1 - i) (ii := j) (by omega)]
            apply congrArg₂ z
            ·
              refine Fin.ext ?_
              dsimp only
            ·
              refine Fin.ext ?_
              dsimp only
              omega
          ·
            rw [hs]
            simp only [LengthSlice.eq.SubMin]
            omega
        else
          rw [dite_eq_right hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_mk (h' := by simp only [Fin.val_cast]; omega)]
          simp only [_root_.add_zero, Pi.zero_apply, hzget]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
              ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 - i : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
            congr 1 <;> omega
          rw [hcast]
          ·
            unfold Function.getSliceFin
            rw [hindices hs]
            dsimp only
            rw [hidx (m := l ⊓ n + u ⊓ n - 1) (nn := l ⊓ n - 1)
              (jj := l ⊓ n - 1 - i) (ii := j) (by omega)]
            apply congrArg₂ z
            ·
              refine Fin.ext ?_
              dsimp only
            ·
              refine Fin.ext ?_
              dsimp only
              omega
          ·
            rw [hs]
            simp only [LengthSlice.eq.SubMin]
            omega
      else
        rw [fin_append_get_right_mk (h' := by omega)]
        if hiB : i < n - u ⊓ n then
          have hju : j < i + u ⊓ n := by
            obtain hu | hu := Nat.le_total u n
            ·
              rw [inf_eq_left.mpr hu]
              omega
            ·
              rw [inf_eq_right.mpr hu]
              omega
          rw [dite_eq_left hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_mk (h' := hju), fin_append_get_right_mk (h' := by simp only [Fin.val_cast]; omega)]
          simp only [_root_.zero_add, Pi.zero_apply, Fin.val_cast, hzget]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
              ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
            congr 1 <;> omega
          rw [hcast]
          ·
            unfold Function.getSliceFin
            rw [hindices hs]
            dsimp only
            rw [hidx (m := l ⊓ n + u ⊓ n - 1) (nn := l ⊓ n + u ⊓ n - 1)
              (jj := l ⊓ n - 1) (ii := j - i) (by omega)]
            apply congrArg₂ z
            ·
              refine Fin.ext ?_
              dsimp only
            ·
              refine Fin.ext ?_
              dsimp only
              omega
          ·
            rw [hs]
            simp only [LengthSlice.eq.SubMin]
            omega
        else
          rw [dite_eq_right hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_right_mk (h' := by simp only [Fin.val_cast]; omega)]
          simp only [_root_.zero_add, Pi.zero_apply, Fin.val_cast, hzget]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
              ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - ((i - (n - u ⊓ n) : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ) : ℤ),
              ((l ⊓ n + u ⊓ n - 1 - (i - (n - u ⊓ n)) : ℕ) : ℤ), 1⟩ := by
            congr 1 <;> omega
          rw [hcast]
          ·
            unfold Function.getSliceFin
            rw [hindices hs]
            dsimp only
            rw [hidx (m := l ⊓ n + u ⊓ n - 1)
              (nn := l ⊓ n + u ⊓ n - 1 - (i - (n - u ⊓ n)))
              (jj := l ⊓ n - 1)
              (ii := j - (i - (n - u ⊓ n) + n - u ⊓ n)) (by omega)]
            apply congrArg₂ z
            ·
              refine Fin.ext ?_
              dsimp only
              omega
            ·
              refine Fin.ext ?_
              dsimp only
              omega
          ·
            rw [hs]
            simp only [LengthSlice.eq.SubMin]
            omega
    else
      rw [dite_eq_right hiA]
      rw [hcast (q := n) (hp := by omega)]
      have hl_eq : l ⊓ n = l := by
        obtain hm | hm := Nat.le_total l n
        · exact inf_eq_left.mpr hm
        ·
          exfalso
          have h1 : l ⊓ n = n := inf_eq_right.mpr hm
          omega
      if hji : j < i then
        rw [fin_append_get_mk (h' := by omega), fin_append_get_right_mk (h' := by simp only [Fin.val_cast]; omega)]
        if hiB : i < n - u ⊓ n then
          rw [dite_eq_left hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_mk (h' := by omega), fin_append_get_mk (h' := hji)]
          simp only [_root_.add_zero, Pi.zero_apply, Fin.val_cast, hzget]
          have hs : (⟨(0 : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
            congr 1
            omega
          rw [hcast]
          ·
            unfold Function.getSliceFin
            rw [hindices hs]
            dsimp only
            rw [hidx (m := l ⊓ n + u ⊓ n - 1) (nn := l ⊓ n - 1)
              (jj := 0) (ii := j - (i - l ⊓ n + 1)) (by omega)]
            apply congrArg₂ z
            ·
              refine Fin.ext ?_
              dsimp only
              omega
            ·
              refine Fin.ext ?_
              dsimp only
              omega
          ·
            rw [hs]
            simp only [LengthSlice.eq.SubMin]
            omega
        else
          rw [dite_eq_right hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_mk (h' := by simp only [Fin.val_cast]; omega)]
          simp only [_root_.add_zero, Pi.zero_apply, Fin.val_cast, hzget]
          have hs : (⟨(0 : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
            congr 1
            omega
          rw [hcast]
          ·
            unfold Function.getSliceFin
            rw [hindices hs]
            dsimp only
            rw [hidx (m := l ⊓ n + u ⊓ n - 1) (nn := l ⊓ n - 1)
              (jj := 0) (ii := j - (i - l ⊓ n + 1)) (by omega)]
            apply congrArg₂ z
            ·
              refine Fin.ext ?_
              dsimp only
              omega
            ·
              refine Fin.ext ?_
              dsimp only
              omega
          ·
            rw [hs]
            simp only [LengthSlice.eq.SubMin]
            omega
      else
        rw [fin_append_get_right_mk (h' := by omega)]
        if hiB : i < n - u ⊓ n then
          have hju : j < i + u ⊓ n := by
            obtain hu | hu := Nat.le_total u n
            ·
              rw [inf_eq_left.mpr hu]
              omega
            ·
              rw [inf_eq_right.mpr hu]
              omega
          rw [dite_eq_left hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_mk (h' := hju), fin_append_get_right_mk (h' := by simp only [Fin.val_cast]; omega)]
          simp only [_root_.zero_add, Pi.zero_apply, Fin.val_cast, hzget]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
              ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
            congr 1 <;> omega
          rw [hcast]
          ·
            unfold Function.getSliceFin
            rw [hindices hs]
            dsimp only
            rw [hidx (m := l ⊓ n + u ⊓ n - 1) (nn := l ⊓ n + u ⊓ n - 1)
              (jj := l ⊓ n - 1) (ii := j - i) (by omega)]
            apply congrArg₂ z
            ·
              refine Fin.ext ?_
              dsimp only
            ·
              refine Fin.ext ?_
              dsimp only
              omega
          ·
            rw [hs]
            simp only [LengthSlice.eq.SubMin]
            omega
        else
          rw [dite_eq_right hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_right_mk (h' := by simp only [Fin.val_cast]; omega)]
          simp only [_root_.zero_add, Pi.zero_apply, Fin.val_cast, hzget]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
              ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - ((i - (n - u ⊓ n) : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ) : ℤ),
              ((l ⊓ n + u ⊓ n - 1 - (i - (n - u ⊓ n)) : ℕ) : ℤ), 1⟩ := by
            congr 1 <;> omega
          rw [hcast]
          ·
            unfold Function.getSliceFin
            rw [hindices hs]
            dsimp only
            rw [hidx (m := l ⊓ n + u ⊓ n - 1)
              (nn := l ⊓ n + u ⊓ n - 1 - (i - (n - u ⊓ n)))
              (jj := l ⊓ n - 1)
              (ii := j - (i - (n - u ⊓ n) + n - u ⊓ n)) (by omega)]
            apply congrArg₂ z
            ·
              refine Fin.ext ?_
              dsimp only
              omega
            ·
              refine Fin.ext ?_
              dsimp only
              omega
          ·
            rw [hs]
            simp only [LengthSlice.eq.SubMin]
            omega
  else
    rw [dite_eq_right hb]
    have hcases : (j : ℤ) ≤ (i : ℤ) - (l : ℤ) ∨ (i : ℤ) + (u : ℤ) ≤ (j : ℤ) := by omega
    if hleft : (j : ℤ) ≤ (i : ℤ) - (l : ℤ) then
      if hiA : i < l ⊓ n then
        exact absurd hiA (by omega)
      else
        rw [dite_eq_right hiA]
        rw [hcast (q := n) (hp := by omega)]
        have hl_eq : l ⊓ n = l := by
          obtain hm | hm := Nat.le_total l n
          · exact inf_eq_left.mpr hm
          ·
            exfalso
            have h1 : l ⊓ n = n := inf_eq_right.mpr hm
            omega
        rw [fin_append_get_mk (h' := by omega), fin_append_get_mk (h' := by simp only [Fin.val_cast]; omega)]
        if hiB : i < n - u ⊓ n then
          rw [dite_eq_left hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_mk (h' := by omega), fin_append_get_mk (h' := by simp only [Fin.val_cast]; omega)]
          simp
        else
          rw [dite_eq_right hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_mk (h' := by simp only [Fin.val_cast]; omega)]
          simp
    else
      if hiA : i < l ⊓ n then
        rw [dite_eq_left hiA]
        rw [hcast (q := n) (hp := by omega)]
        rw [fin_append_get_right_mk (h' := by omega)]
        if hiB : i < n - u ⊓ n then
          rw [dite_eq_left hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_right_mk (h' := by omega)]
          simp
        else
          rw [dite_eq_right hiB]
          rw [hcast (q := n) (hp := by omega)]
          omega
      else
        rw [dite_eq_right hiA]
        rw [hcast (q := n) (hp := by omega)]
        rw [fin_append_get_right_mk (h' := by omega)]
        if hiB : i < n - u ⊓ n then
          rw [dite_eq_left hiB]
          rw [hcast (q := n) (hp := by omega)]
          rw [fin_append_get_right_mk (h' := by omega)]
          simp
        else
          rw [dite_eq_right hiB]
          rw [hcast (q := n) (hp := by omega)]
          omega

/--
The band-masked softmax: the sliding-window local attention of BERT-style encoders and of modern
LLM decoders, a one-dimensional analogue of the local receptive field of a CNN. The band enters
the masked-softmax primitive as an additive negative-infinity mask (Vaswani et al.,
[Attention Is All You Need](https://arxiv.org/abs/1706.03762)); per-token local windows of this
shape are canonical sliding-window BERT (Beltagy et al.,
[Longformer](https://arxiv.org/abs/2004.05150)), computed here in the compact sliding-chunk form,
as well as the local/banded sparsity of sparse attention (Child et al.,
[Sparse Transformers](https://arxiv.org/abs/1904.10509); Zaheer et al.,
[BigBird](https://arxiv.org/abs/2007.14062)), and the sliding-window attention of modern
decoders (Jiang et al., [Mistral 7B](https://arxiv.org/abs/2310.06825)). Full bidirectional
attention (Devlin et al., [BERT](https://arxiv.org/abs/1810.04805)) is the baseline the
sliding-window variant departs from.

Each query attends to a window of nearby tokens. The four blocks store the normalized
weights by their offset from the query. Reassembling the blocks returns each weight to
its original column and fills positions outside the window with zeros. Clamping the
window at sequence boundaries accounts for the name `SlicedRelu` in the Python source.

The sibling `..._Stack_MulLogSumExp` lemmas in this folder state the same algorithm for
log-sum-exp weights, the numerically stable form.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (n - u ⊓ n + u ⊓ n = n) := ⟨Nat.sub_add_cancel inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
      ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ (l ⊓ n + u ⊓ n - 1) = i) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
        ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
      ⟨((l ⊓ n - 1 - i : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
      congr 1 <;> omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩
      (l ⊓ n + u ⊓ n - 1) = (l ⊓ n - 1)) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hs : (⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
        omega
      rw [hs]
      simp only [LengthSlice.eq.SubMin]
      omega
  have : Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1,
      ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩
      (l ⊓ n + u ⊓ n - 1) = u ⊓ n) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
          ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
        ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1 <;> omega
      rw [hs]
      simp only [LengthSlice.eq.SubMin]
      omega
  have : ∀ i : Fin (u ⊓ n), Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1,
      ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ), 1⟩
      (l ⊓ n + u ⊓ n - 1) = (u ⊓ n - i)) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
        ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ), 1⟩ : Slice) =
      ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + u ⊓ n - 1 - i : ℕ) : ℤ), 1⟩ := by
      congr 1 <;> omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (i + (n - i) = n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - l ⊓ n),
      Fact (i + 1 + (l ⊓ n - 1) + (n - i - l ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - u ⊓ n),
      Fact (i + u ⊓ n + (n - i - u ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  have : ∀ i : Fin (u ⊓ n),
      Fact (i + n - u ⊓ n + (u ⊓ n - i) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  have : Fact (l ⊓ n - 1 + u ⊓ n = l ⊓ n + u ⊓ n - 1) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · rw [inf_eq_right.mpr (Nat.zero_le l), inf_eq_right.mpr (Nat.zero_le u)]
    · exact (Nat.sub_add_comm (le_inf (Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)) hn)).symm
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n = i) := by
    intro i
    refine ⟨?_⟩
    simp only [LengthSlice.eq.SubMin]
    have hi := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - 1 - (i : ℕ) + (i : ℕ) = l ⊓ n - 1) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    rw [Nat.sub_add_cancel]
    omega
  have : ∀ i : Fin (n - l ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n - 1) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := inf_le_right (a := l) (b := n)
    have hs : (⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨(((i : ℕ) + 1 : ℕ) : ℤ), (((i : ℕ) + l ⊓ n : ℕ) : ℤ), 1⟩ := by rfl
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    have hin : (i : ℕ) + l ⊓ n ≤ n := by omega
    simp only [Nat.min_eq_left hin]
    omega
  have : ∀ i : Fin (n - u ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ), 1⟩ n = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hu := inf_le_right (a := u) (b := n)
    rw [← Nat.cast_add, LengthSlice.eq.SubMin]
    have hin : (i : ℕ) + u ⊓ n ≤ n := by omega
    simp only [Nat.min_eq_left hin]
    omega
  have : ∀ i : Fin (u ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = u ⊓ n - i) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hun := inf_le_right (a := u) (b := n)
    have hs : (⟨((i : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((i + n - u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
      congr 1
      omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n), Fact (u ⊓ n - (i : ℕ) + (i : ℕ) = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    rw [Nat.sub_add_cancel]
    omega
  let L := l ⊓ n
  let U := u ⊓ n
  let z : ℝ ^ [n, L + U - 1] :=
    (Matrix.hstack (m := n) (n := L - 1)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (L - 1) → ℝ))
        ([i < n - L] (A[i + L, i + 1:i + L].exp : Fin (L - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - U] (A[i, i:i + U].exp : Fin U → ℝ))
        ([i < U] ((A[i + n - U, i + n - U:n].exp : Fin (U - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin U → ℝ)) :
        ℝ ^ [n, U]) :
      ℝ ^ [n, L + U - 1]) / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum))ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑((Matrix.vstack
          ([i < L]
            (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[L - 1 - i: L - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
          ([i < n - L]
            ((0 : Fin (i + 1) → ℝ) ++ ((z[i + L]'(by omega))[0: L - 1] : Fin (L - 1) → ℝ) ++ (0 : Fin (n - i - L) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n]) + (Matrix.vstack
            ([i < n - U]
              ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[L - 1: L + U - 1] : Fin U → ℝ) ++ (0 : Fin (n - i - U) → ℝ) : Fin n → ℝ))
            ([i < U]
              ((0 : Fin (i + n - U) → ℝ) ++ ((z[i + n - U]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[L - 1: L + U - 1 - i] : Fin (U - i) → ℝ) : Fin n → ℝ)) :
            ℝ ^ [n, n])) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L U z i j
  have hget (hb : (i : ℤ) - (l : ℤ) < (j : ℤ) ∧ (j : ℤ) < (i : ℤ) + (u : ℤ)) :
    z i ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat,
        idx_bound hb.1 hb.2⟩ =
      Real.exp (A i j) / (∑ t ∈ Finset.univ.filter
          (fun t : Fin n => ((i : ℤ) - (l : ℤ) < (t : ℤ) ∧ (t : ℤ) < (i : ℤ) + (u : ℤ))),
          Real.exp (A i t)) := by
    have hjn : (j : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
    have hk0 : 0 ≤ (j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1 := by
      have hi : (i : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
      have hj : 0 ≤ (j : ℤ) := Int.natCast_nonneg _
      obtain hm | hm := Nat.le_total l n
      ·
        rw [inf_eq_left.mpr hm]
        linarith [hb.1]
      ·
        rw [inf_eq_right.mpr hm]
        omega
    have hli : 1 ≤ l ⊓ n :=
      le_inf (Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)) (by omega)
    have hlu : u ⊓ n ≤ n := inf_le_right
    have hme : l ⊓ n - 1 + 1 = l ⊓ n := Nat.sub_add_cancel hli
    have hidx:
      (i : ℤ) + (((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat : ℤ) - ((l ⊓ n : ℕ) : ℤ) + 1 = (j : ℤ) := by
      rw [Int.toNat_of_nonneg hk0]
      ring
    have hW : l ⊓ n - 1 + u ⊓ n = l ⊓ n + u ⊓ n - 1 := by
      obtain rfl | hn := Nat.eq_zero_or_pos n
      · rw [inf_eq_right.mpr (Nat.zero_le l), inf_eq_right.mpr (Nat.zero_le u)]
      · exact (Nat.sub_add_comm (le_inf (Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)) hn)).symm
    have : Fact (l ⊓ n - 1 + u ⊓ n = l ⊓ n + u ⊓ n - 1) := ⟨hW⟩
    have hcastCol {q : ℕ} [Fact (l ⊓ n - 1 + u ⊓ n = q)]
      (M : ℝ ^ [n, l ⊓ n - 1 + u ⊓ n]) :
        (M : ℝ ^ [n, q]) =
          Matrix.reindex (Equiv.refl (Fin n))
            (finCongr (Fact.out : l ⊓ n - 1 + u ⊓ n = q)) M := by
      obtain rfl : l ⊓ n - 1 + u ⊓ n = q := Fact.out
      ext x y
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_refl]
    have hdiv (M : ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) (c : Fin (l ⊓ n + u ⊓ n - 1)) :
      (M / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum))ᵀ) i c =
        M i c / (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum := by
      rfl
    simp only [z, L, U]
    rw [hdiv]
    rw [slice_exp_sum_eq A i]
    rw [hcastCol (q := l ⊓ n + u ⊓ n - 1),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le inf_le_right),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel inf_le_right)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
      Equiv.refl_apply]
    if hjlt : (j : ℤ) < (i : ℤ) then
      have hk_lt : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat < l ⊓ n - 1 := by
        omega
      rw [dite_eq_left hk_lt]
      if hil : i < l ⊓ n then
        have hg : ¬(i + ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat < l ⊓ n - 1) := by
          omega
        rw [dite_eq_left hil]
        congr 1
        have hout : l ⊓ n - 1 - (i : ℕ) + (i : ℕ) = l ⊓ n - 1 := by
          have hi := hil
          omega
        have hkge : l ⊓ n - 1 - (i : ℕ) ≤
            ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat := by
          omega
        have hlen : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat <
            l ⊓ n - 1 - (i : ℕ) + (i : ℕ) := by
          have hi := hil
          omega
        have hidxI : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1 - (i : ℕ)) < (i : ℕ) := by
          omega
        have hsliceLen : Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n = (i : ℕ) := by
          simp only [LengthSlice.eq.SubMin]
          have hi := i.isLt
          have hmin := inf_le_right (a := l) (b := n)
          omega
        have hidxSlice : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1 - (i : ℕ)) < Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n := by
          rw [LengthSlice.eq.SubMin]
          have hin : (i : ℕ) ≤ n := le_of_lt i.isLt
          simp only [Nat.min_eq_left hin]
          omega
        rw [cast_fun_apply hout]
        change ((0 : Fin (l ⊓ n - 1 - (i : ℕ)) → ℝ) ++ (cast (congrArg (fun k => Fin k → ℝ) hsliceLen) (Function.exp (Function.getSliceFin A[i] ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩)) : Fin (i : ℕ) → ℝ)) ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat, hlen⟩ = Real.exp A[i, j]
        rw [fin_append_get_right_mk _ _ hlen hkge]
        rw [cast_fun_apply hsliceLen]
        change Function.exp (Function.getSliceFin A[i] ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩) (Fin.cast hsliceLen.symm ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1 - (i : ℕ)), hidxI⟩) = Real.exp A[i, j]
        simp only [Function.exp, Exp.exp]
        apply congrArg Real.exp
        change Function.getSliceFin A[i] ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1 - (i : ℕ)), hidxSlice⟩ = A[i, j]
        have hsliceIdx : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1 - (i : ℕ)) < (i : ℕ) ⊓ n - 0 := by
          have hin : (i : ℕ) ≤ n := le_of_lt i.isLt
          simp only [Nat.min_eq_left hin]
          simpa using hidxI
        have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
          (m := n) (n := (i : ℕ)) (j := 0)
          (i := ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1 - (i : ℕ)))
          (α := ℝ) hsliceIdx A[i]
        simp only [GetElem.getElem] at hslice ⊢
        rw [hslice]
        congr 1
        apply Fin.ext
        dsimp only
        have hk_val := Int.toNat_of_nonneg hk0
        omega
      else
        rw [dite_eq_right hil]
        congr 1
        have hge : l ⊓ n ≤ (i : ℕ) := by omega
        simp only [Nat.sub_add_cancel hge]
        have hsliceLen : Slice.length ⟨(((i : ℕ) - l ⊓ n : ℕ) : ℤ) + 1, (((i : ℕ) - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n = (l ⊓ n - 1) := by
          have hi := i.isLt
          have hm := hli
          have hs : (⟨(((i : ℕ) - l ⊓ n : ℕ) : ℤ) + 1, (((i : ℕ) - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) = ⟨(((i : ℕ) - l ⊓ n + 1 : ℕ) : ℤ), (((i : ℕ) - l ⊓ n + l ⊓ n : ℕ) : ℤ), 1⟩ := by rfl
          rw [hs, LengthSlice.eq.SubMin]
          have hhin : (i : ℕ) - l ⊓ n + l ⊓ n ≤ n := by omega
          simp only [Nat.min_eq_left hhin]
          omega
        rw [cast_fun_apply hsliceLen]
        have hidxK : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat < (l ⊓ n - 1) := by
          have hj := hjlt
          have hm := hli
          omega
        change Function.exp (Function.getSliceFin A[i] ⟨(((i : ℕ) - l ⊓ n : ℕ) : ℤ) + 1, (((i : ℕ) - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩) (Fin.cast hsliceLen.symm ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat, hidxK⟩) = Real.exp A[i, j]
        simp only [Function.exp, Exp.exp]
        apply congrArg Real.exp
        have hidxSlice : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat < Slice.length ⟨(((i : ℕ) - l ⊓ n : ℕ) : ℤ) + 1, (((i : ℕ) - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n := by
          rwa [hsliceLen]
        change Function.getSliceFin A[i] ⟨(((i : ℕ) - l ⊓ n + 1 : ℕ) : ℤ), (((i : ℕ) - l ⊓ n + l ⊓ n : ℕ) : ℤ), 1⟩ ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat, hidxSlice⟩ = A[i, j]
        have hsliceIdx : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat < ((i : ℕ) - l ⊓ n + l ⊓ n) ⊓ n - ((i : ℕ) - l ⊓ n + 1) := by
          have hi := i.isLt
          have hm := hli
          omega
        have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
          (m := n) (n := (i : ℕ) - l ⊓ n + l ⊓ n) (j := (i : ℕ) - l ⊓ n + 1)
          (i := ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat)
          (α := ℝ) hsliceIdx A[i]
        simp only [GetElem.getElem] at hslice ⊢
        rw [hslice]
        congr 1
        apply Fin.ext
        dsimp only
        have hk_val := Int.toNat_of_nonneg hk0
        omega
    else
      have hg1 : ¬((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat < l ⊓ n - 1 := by
        omega
      rw [dite_eq_right hg1]
      if hiu : i < n - u ⊓ n then
        rw [dite_eq_left hiu]
        congr 1
        have hsliceLen : Slice.length ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ), 1⟩ n = (u ⊓ n) := by
          have hi := hiu
          have hu := inf_le_right (a := u) (b := n)
          rw [← Nat.cast_add, LengthSlice.eq.SubMin]
          have hin : (i : ℕ) + u ⊓ n ≤ n := by omega
          simp only [Nat.min_eq_left hin]
          omega
        rw [cast_fun_apply hsliceLen]
        have hidxU : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1) < u ⊓ n := by
          have hi := hiu
          have hu := inf_le_right (a := u) (b := n)
          have hge : (i : ℕ) ≤ (j : ℕ) := by omega
          omega
        change Function.exp (Function.getSliceFin A[i] ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ), 1⟩) (Fin.cast hsliceLen.symm ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1), hidxU⟩) = Real.exp A[i, j]
        simp only [Function.exp, Exp.exp]
        apply congrArg Real.exp
        have hidxSlice : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1) < Slice.length ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ), 1⟩ n := by
          rwa [hsliceLen]
        change Function.getSliceFin A[i] ⟨((i : ℕ) : ℤ), (((i : ℕ) + u ⊓ n : ℕ) : ℤ), 1⟩ ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1), hidxSlice⟩ = A[i, j]
        have hsliceIdx : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1) < ((i : ℕ) + u ⊓ n) ⊓ n - (i : ℕ) := by
          have hi := hiu
          have hu := inf_le_right (a := u) (b := n)
          have hin : (i : ℕ) + u ⊓ n ≤ n := by omega
          simp only [Nat.min_eq_left hin]
          omega
        have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
          (m := n) (n := (i : ℕ) + u ⊓ n) (j := (i : ℕ))
          (i := ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1))
          (α := ℝ) hsliceIdx A[i]
        simp only [GetElem.getElem] at hslice ⊢
        rw [hslice]
        congr 1
        apply Fin.ext
        dsimp only
        have hk_val := Int.toNat_of_nonneg hk0
        omega
      else
        rw [dite_eq_right hiu]
        congr 1
        have hi := i.isLt
        have hu := inf_le_right (a := u) (b := n)
        have hrow : (i : ℕ) - (n - u ⊓ n) + n - u ⊓ n = (i : ℕ) := by omega
        have hs : (⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((i : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
          congr 1
          omega
        have hSlice : Slice.length ⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n =
            u ⊓ n - ((i : ℕ) - (n - u ⊓ n)) := by
          rw [hs]
          simp only [LengthSlice.eq.SubMin]
          omega
        have hApp : u ⊓ n - ((i : ℕ) - (n - u ⊓ n)) + ((i : ℕ) - (n - u ⊓ n)) = u ⊓ n := by omega
        have hcolApp : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1) <
            u ⊓ n - ((i : ℕ) - (n - u ⊓ n)) + ((i : ℕ) - (n - u ⊓ n)) := by omega
        have hcolLeft : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1) <
            u ⊓ n - ((i : ℕ) - (n - u ⊓ n)) := by omega
        rw [cast_fun_apply hApp]
        change (((cast (congrArg (fun k => Fin k → ℝ) hSlice)
            (Function.exp (Function.getSliceFin A[(i : ℕ) - (n - u ⊓ n) + n - u ⊓ n]
              ⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩)) :
            Fin (u ⊓ n - ((i : ℕ) - (n - u ⊓ n))) → ℝ) ++ (0 : Fin ((i : ℕ) - (n - u ⊓ n)) → ℝ)) ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1), hcolApp⟩ :
            ℝ) = Real.exp (A i j)
        rw [fin_append_get_mk _ _ hcolApp hcolLeft]
        rw [cast_fun_apply hSlice]
        simp only [hrow]
        have hidx : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1) <
            Slice.length ⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n := by
          rwa [hSlice]
        change Function.exp (Function.getSliceFin A[i]
          ⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩)
          ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1), hidx⟩ = Real.exp (A i j)
        simp only [Function.exp, Exp.exp]
        apply congrArg Real.exp
        rw [Eq.rec
          (motive := fun t e =>
            Function.getSliceFin A[i]
                ⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩
                ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1), hidx⟩ =
              Function.getSliceFin A[i] t
                ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1), e ▸ hidx⟩)
          rfl hs]
        have hsliceIdx : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1) <
            n ⊓ n - (i : ℕ) := by omega
        have hidx2 : ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1) <
            Slice.length ⟨((i : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n := by
          simpa only [LengthSlice.eq.SubMin] using hsliceIdx
        change Function.getSliceFin A[i]
          ⟨((i : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩
          ⟨((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1), hidx2⟩ = A[i, j]
        have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
          (m := n) (n := n) (j := (i : ℕ))
          (i := ((j : ℤ) - (i : ℤ) + ((l ⊓ n : ℕ) : ℤ) - 1).toNat - (l ⊓ n - 1))
          (α := ℝ) hsliceIdx A[i]
        simp only [GetElem.getElem] at hslice ⊢
        rw [hslice]
        congr 1
        apply Fin.ext
        dsimp only
        have hk_val := Int.toNat_of_nonneg hk0
        omega
  have hband := XEqSoftmaxAdd_Mul_InftyStack_Ite_DivExp_Sum_0 (l := l) (u := u) A
  refine (hband i j).trans (XEq.of.Eq ?_)
  simp only [Matrix.of_apply, Set.mem_Ioo]
  rw [scatter_get]
  simp only [GetElem.fin]
  simp only [GetElem.getElem]
  if hb : ((i : ℤ) - (l : ℤ) < (j : ℤ) ∧ (j : ℤ) < (i : ℤ) + (u : ℤ)) then
    have hslice := slice_exp_sum_eq (l := l) (u := u) A i
    simp only [GetElem.getElem] at hslice
    rw [dite_eq_left hb, ite_eq_left hb, hget hb, hslice]
    exact (Filter.Germ.const_div _ _).symm
  else
    rw [dite_eq_right hb, ite_eq_right hb]
    rfl

set_option maxHeartbeats 800000


private lemma append_apply {a b : ℕ}
-- given
  (x : Fin a → ℝ) (y : Fin b → ℝ) (j : Fin (a + b)) :
-- imply
  (x ++ y) j = if h : j.val < a then x ⟨j.val, h⟩ else y ⟨j.val - a, by omega⟩ := by
-- proof
  obtain ⟨k, hk⟩ := j
  change Fin.append x y ⟨k, hk⟩ = _
  split
  ·
    rename_i h
    conv_lhs => rw [← Fin.castAdd_castLT b ⟨k, hk⟩ h, Fin.append_left]
    rfl
  ·
    rename_i h
    conv_lhs => rw [← Fin.natAdd_subNat_cast (i := ⟨k, hk⟩) (Nat.le_of_not_gt h), Fin.append_right]
    rfl

private lemma cast_apply {a b : ℕ}
-- given
  (e : (Fin a → ℝ) = (Fin b → ℝ)) (h : a = b) (x : Fin a → ℝ) (j : Fin b) :
-- imply
  cast e x j = x ⟨j.val, by omega⟩ := by
-- proof
  subst h
  rfl

private lemma slice_apply {a b n : ℕ}
-- given
  (x : Fin n → ℝ)
  (j : Fin (Slice.length ⟨(a : ℤ), (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨(a : ℤ), (b : ℤ), 1⟩ j = x ⟨a + j.val, by have hj := j.isLt; simp only [LengthSlice.eq.SubMin] at hj; omega⟩ := by
-- proof
  have hj := j.isLt
  simp only [LengthSlice.eq.SubMin] at hj
  exact Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun hj x

private lemma slice_length_zero
-- given
  (b n : ℕ) :
-- imply
  Slice.length ⟨0, b, 1⟩ n = b ⊓ n - 0 :=
-- proof
  LengthSlice.eq.SubMin b n 0

private lemma slice_zero {b n : ℕ}
-- given
  (x : Fin n → ℝ)
  (j : Fin (Slice.length ⟨0, (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨0, (b : ℤ), 1⟩ j = x ⟨0 + j.val, by have hj := j.isLt; simp only [slice_length_zero] at hj; omega⟩ :=
-- proof
  slice_apply (a := 0) (b := b) x j

/--
The compact band has \(L\) slots before the diagonal and \(U\) after it.
Including the diagonal gives \(L+U+1\) columns. Pad missing columns with zero,
normalize each row, then add the strictly lower and upper blocks.

This is the TensorFlow-safe formulation of the band-masked softmax window: it
has the same window entries and row sums as the torch counterpart
`Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append`, and differs
only in the four-block row partition. With \(l' = l \sqcap n\) and
\(u' = u \sqcap n\), under \(l,u,n \ge 2\), the torch SlicedRelu partition keeps
the boundary rows \(l'-1\) and \(n-u'\) in the top blocks, so its bottom-left
stack has \(n-l'\) rows and its top-right stack has \(n-u'\) rows; each becomes
empty once the window saturates the sequence, \(l \ge n\) or \(u \ge n\) (for
example \(n=2\), \(l=u=2\) stacks two empty blocks). Stacking zero-shaped
tensors is a known TensorFlow limitation (`tf.stack` of an empty list fails,
graph-mode shape inference breaks on zero-sized dimensions, and XLA/TPU
require static non-zero shapes), whereas PyTorch supports empty tensors
natively. This `.tf` formulation instead assigns the boundary rows \(l'-1\) and
\(n-u'\) to the bottom blocks, giving the four stack heights \(l'-1\),
\(n-l'+1\), \(n-u'+1\), and \(u'-1\), all \(\ge 1\) for all \(l,u,n \ge 2\):
never empty, which is why it works in TensorFlow. Its window zero-pads are all
positive too; the only empty slice is the unavoidable left context at row
\(0\), which is concatenated after non-empty zero padding rather than stacked.
-/
@[path]
private lemma tf
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  let L := l ⊓ n - 1
  let U := u ⊓ n - 1
  have : Fact (L + (n - L) = n) := ⟨by unfold L; omega⟩
  have : Fact (n - U + U = n) := ⟨by unfold U; omega⟩
  have : ∀ i : Fin L, Fact (L - i.val + i.val = L) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin L, Fact (i.val + (n - i.val) = n) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin (n - L), Fact (i.val + L + (n - i.val - L) = n) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin (n - U), Fact (i.val + U + 1 + (n - i.val - U - 1) = n) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin U, Fact (U - i.val + (i.val + 1) = U + 1) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin U, Fact (n - U + i.val + (U - i.val) = n) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin L, Fact (Slice.length ⟨0, i.val, 1⟩ n = i.val) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [slice_length_zero]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin (n - L), Fact (Slice.length ⟨i.val, ↑(i.val + L), 1⟩ n = L) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin (n - U), Fact (Slice.length ⟨i.val, ↑(i.val + U + 1), 1⟩ n = U + 1) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin U, Fact (Slice.length ⟨↑(n - U + i.val), n, 1⟩ n = U - i.val) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin L, Fact (Slice.length ⟨↑(L - i.val), L, 1⟩ (L + U + 1) = i.val) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : Fact (Slice.length ⟨0, L, 1⟩ (L + U + 1) = L) := by
    refine ⟨?_⟩
    rw [slice_length_zero]
    dsimp only [L, U] at *
    omega
  have : Fact (Slice.length ⟨L, ↑(L + U + 1), 1⟩ (L + U + 1) = U + 1) := by
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin U, Fact (Slice.length ⟨L, ↑(L + U - i.val), 1⟩ (L + U + 1) = U - i.val) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  let z : ℝ ^ [n, L + U + 1] :=
    (Matrix.hstack (m := n) (n := L)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - i) → ℝ) ++ (A[i, 0:i].exp : Fin i → ℝ) : Fin L → ℝ))
        ([i < n - L] (A[i + L, i:(i + L : ℕ)].exp : Fin L → ℝ)))
      (Matrix.vstack
        ([i < n - U] (A[i, i:(i + U + 1 : ℕ)].exp : Fin (U + 1) → ℝ))
        ([i < U] ((A[n - U + i, (n - U + i : ℕ):n].exp : Fin (U - i) → ℝ) ++ (0 : Fin (i + 1) → ℝ) : Fin (U + 1) → ℝ)) :
        ℝ ^ [n, U + 1])) / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum))ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑((Matrix.vstack
      ([i < L] (((z[i]'(by unfold L at *; omega))[(L - i : ℕ):L] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - L] ((0 : Fin i → ℝ) ++ ((z[i + L]'(by omega))[0:L] : Fin L → ℝ) ++ (0 : Fin (n - i - L) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) + (Matrix.vstack
      ([i < n - U] ((0 : Fin i → ℝ) ++ ((z[i]'(by omega))[L:(L + U + 1 : ℕ)] : Fin (U + 1) → ℝ) ++ (0 : Fin (n - i - U - 1) → ℝ) : Fin n → ℝ))
      ([i < U] ((0 : Fin (n - U + i) → ℝ) ++ ((z[n - U + i]'(by unfold U at *; omega))[L:(L + U - i : ℕ)] : Fin (U - i) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n])) := by
-- proof
  intro L U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z i j
  have hz (i : Fin n) (c : Fin (L + U + 1)) :
    z i c = (if h : L ≤ i.val + c.val ∧ i.val + c.val - L < n then
      Real.exp (A i ⟨i.val + c.val - L, h.2⟩) else 0) / (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum := by
    have div_get (M : ℝ ^ [n, L + U + 1]) (v : Fin n → Fin 1 → ℝ) :
      (M / v) i c = M i c / v i 0 := rfl
    unfold z
    rw [div_get]
    congr 1
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le (show L ≤ n by unfold L; omega)),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel (show U ≤ n by have := i.isLt; unfold U; omega))]
    simp only [
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
      Equiv.refl_apply]
    split_ifs <;> try omega
    all_goals try simp (disch := first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin]; omega) [-Int.natCast_add, cast_apply, append_apply, Function.exp, slice_apply]
    all_goals (try split_ifs) <;> try omega
    all_goals try simp (disch := first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin, Fin.val_cast]; omega) [-Int.natCast_add, cast_apply, Function.exp, slice_apply, Fin.val_cast, GetElem.getElem]
    all_goals
      apply congrArg Real.exp
      try rw [slice_zero]
      congr 1
      apply Fin.ext
      simp
      omega
  have hband := XEqSoftmaxAdd_Mul_InftyStack_Ite_DivExp_Sum_0 (l := l) (u := u) A
  refine (hband i j).trans (XEq.of.Eq ?_)
  simp only [Matrix.of_apply, Set.mem_Ioo]
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le (show L ≤ n by unfold L; omega)),
    CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel (show U ≤ n by unfold U; omega))]
  simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack,
    Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  split_ifs <;> try omega
  all_goals
    simp (disch := first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin, Fin.val_cast]; omega)
      [-Int.natCast_add, cast_apply, append_apply, slice_apply, slice_zero, GetElem.getElem]
  all_goals
    dsimp only [L, U] at *
    split_ifs <;> try omega
  all_goals
    (try simp only [hz])
  all_goals (try split_ifs) <;> try omega
  all_goals
    have col {a : ℕ} {h : a < n} (ha : a = j.val) : (⟨a, h⟩ : Fin n) = j := Fin.ext ha
    simp (disch := omega) [col, GetElem.getElem]
  all_goals
    exfalso
    have hl : 1 ≤ l ⊓ n := by
      have hj := j.isLt
      have hl := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      omega
    have hu : 1 ≤ u ⊓ n := by
      have hj := j.isLt
      have hu := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
      omega
    try rw [Nat.add_sub_cancel] at *
    try rw [Nat.sub_add_cancel hu] at *
    dsimp only [L, U] at *
    simp only [Fin.lt_def, not_lt] at *
    omega


-- created on 2022-01-02
-- updated on 2026-12-15
