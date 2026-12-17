import Lemma.Matrix.Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append
import Def.Function.Type
import Def.LinearAlgebra.Matrix.BandPart
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.TypeStar
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Initialize.Tactic.Attr.Basic
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.Set.In_Ioo.is.Lt.Lt
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith
import Syntax.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Set.Defs
open Matrix List Vector Fin Set Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append
open scoped Matrix
set_option maxHeartbeats 800000


/--
The compact band stores the diagonal at column l ⊓ n − 1. Off-band entries are zero.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (n - u ⊓ n + u ⊓ n = n) := ⟨Nat.sub_add_cancel inf_le_right⟩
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
  let z : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1])
  A.band_part (l - 1) (u - 1) =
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
            ℝ ^ [n, n])) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z
  ext i j
  have hband : (A.band_part (l - 1) (u - 1)) i j =
      (if (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ)) then A i j else 0) := by
    simp only [Matrix.band_part, Matrix.of_apply, Set.mem_Ioo, Nat.cast_one]
    have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
    have hcastl : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
    have hcastu : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
    rw [hcastl, hcastu]
    if h : (i : ℤ) - (l : ℤ) < (j : ℤ) ∧ (j : ℤ) < (i : ℤ) + (u : ℤ) then
      have hc : -((l : ℤ) - 1) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ (u : ℤ) - 1 ∧
          (1 : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l : ℤ) - 1) :=
        ⟨by omega, by omega, one_dvd _⟩
      rw [ite_eq_left h, ite_eq_left hc]
    else
      have hc : ¬(-((l : ℤ) - 1) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ (u : ℤ) - 1 ∧
          (1 : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l : ℤ) - 1)) := by
        rintro ⟨h1, h2, _⟩
        exact h ⟨by omega, by omega⟩
      rw [ite_eq_right h, ite_eq_right hc]
  rw [hband]
  have hget (hb : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ))) :
    z[i][l ⊓ n + (j : ℕ) - (i : ℕ) - 1]'(by simp only [Set.mem_Ioo] at hb; omega) = A i j := by
    have hb' : (i : ℤ) - (l : ℤ) < (j : ℤ) ∧ (j : ℤ) < (i : ℤ) + (u : ℤ) :=
      (In_Ioo.is.Lt.Lt ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ))).mp hb
    change z i ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1, by omega⟩ = _
    have hjn : (j : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
    have hli : 1 ≤ l ⊓ n :=
      le_inf (Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)) (by omega)
    have hlu : u ⊓ n ≤ n := inf_le_right
    have hme : l ⊓ n - 1 + 1 = l ⊓ n := Nat.sub_add_cancel hli
    have hidx:
      (i : ℤ) + ((l ⊓ n + (j : ℕ) - (i : ℕ) - 1 : ℕ) : ℤ) - ((l ⊓ n : ℕ) : ℤ) + 1 = (j : ℤ) := by
      omega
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
    simp only [z]
    rw [hcastCol (q := l ⊓ n + u ⊓ n - 1),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le inf_le_right),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel inf_le_right)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
      Equiv.refl_apply]
    if hjlt : (j : ℤ) < (i : ℤ) then
      have hk_lt : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 < l ⊓ n - 1 := by
        omega
      rw [dite_eq_left hk_lt]
      if hil : i < l ⊓ n then
        have hg : ¬(i + (l ⊓ n + (j : ℕ) - (i : ℕ) - 1) < l ⊓ n - 1) := by
          omega
        rw [dite_eq_left hil]
        have hout : l ⊓ n - 1 - (i : ℕ) + (i : ℕ) = l ⊓ n - 1 := by
          have hi := hil
          omega
        have hkge : l ⊓ n - 1 - (i : ℕ) ≤
            l ⊓ n + (j : ℕ) - (i : ℕ) - 1 := by
          omega
        have hlen : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 <
            l ⊓ n - 1 - (i : ℕ) + (i : ℕ) := by
          have hi := hil
          omega
        have hidxI : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1 - (i : ℕ)) < (i : ℕ) := by
          omega
        have hsliceLen : Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n = (i : ℕ) := by
          simp only [LengthSlice.eq.SubMin]
          have hi := i.isLt
          have hmin := inf_le_right (a := l) (b := n)
          omega
        have hidxSlice : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1 - (i : ℕ)) < Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n := by
          rw [LengthSlice.eq.SubMin]
          have hin : (i : ℕ) ≤ n := le_of_lt i.isLt
          simp only [Nat.min_eq_left hin]
          omega
        rw [GetCast.eq.Get.of.Eq.fun.fun hout]
        change ((0 : Fin (l ⊓ n - 1 - (i : ℕ)) → ℝ) ++ (cast (congrArg (fun k => Fin k → ℝ) hsliceLen) ((Function.getSliceFin A[i] ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩)) : Fin (i : ℕ) → ℝ)) ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1, hlen⟩ = A[i, j]
        rw [fin_append_get_right_mk _ _ hlen hkge]
        rw [GetCast.eq.Get.of.Eq.fun.fun hsliceLen]
        change (Function.getSliceFin A[i] ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩) (Fin.cast hsliceLen.symm ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1 - (i : ℕ)), hidxI⟩) = A[i, j]
        change Function.getSliceFin A[i] ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1 - (i : ℕ)), hidxSlice⟩ = A[i, j]
        have hsliceIdx : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1 - (i : ℕ)) < (i : ℕ) ⊓ n - 0 := by
          have hin : (i : ℕ) ≤ n := le_of_lt i.isLt
          simp only [Nat.min_eq_left hin]
          simpa using hidxI
        have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
          (m := n) (n := (i : ℕ)) (j := 0)
          (i := l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1 - (i : ℕ)))
          (α := ℝ) hsliceIdx A[i]
        simp only [GetElem.getElem] at hslice ⊢
        rw [hslice]
        congr 1
        apply Fin.ext
        dsimp only
        omega
      else
        rw [dite_eq_right hil]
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
        rw [GetCast.eq.Get.of.Eq.fun.fun hsliceLen]
        have hidxK : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 < (l ⊓ n - 1) := by
          have hj := hjlt
          have hm := hli
          omega
        change (Function.getSliceFin A[i] ⟨(((i : ℕ) - l ⊓ n : ℕ) : ℤ) + 1, (((i : ℕ) - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩) (Fin.cast hsliceLen.symm ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1, hidxK⟩) = A[i, j]
        have hidxSlice : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 < Slice.length ⟨(((i : ℕ) - l ⊓ n : ℕ) : ℤ) + 1, (((i : ℕ) - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n := by
          rwa [hsliceLen]
        change Function.getSliceFin A[i] ⟨(((i : ℕ) - l ⊓ n + 1 : ℕ) : ℤ), (((i : ℕ) - l ⊓ n + l ⊓ n : ℕ) : ℤ), 1⟩ ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1, hidxSlice⟩ = A[i, j]
        have hsliceIdx : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 < ((i : ℕ) - l ⊓ n + l ⊓ n) ⊓ n - ((i : ℕ) - l ⊓ n + 1) := by
          have hi := i.isLt
          have hm := hli
          omega
        have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
          (m := n) (n := (i : ℕ) - l ⊓ n + l ⊓ n) (j := (i : ℕ) - l ⊓ n + 1)
          (i := l ⊓ n + (j : ℕ) - (i : ℕ) - 1)
          (α := ℝ) hsliceIdx A[i]
        simp only [GetElem.getElem] at hslice ⊢
        rw [hslice]
        congr 1
        apply Fin.ext
        dsimp only
        omega
    else
      have hg1 : ¬l ⊓ n + (j : ℕ) - (i : ℕ) - 1 < l ⊓ n - 1 := by
        omega
      rw [dite_eq_right hg1]
      if hiu : i < n - u ⊓ n then
        rw [dite_eq_left hiu]
        have hsliceLen : Slice.length ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ), 1⟩ n = (u ⊓ n) := by
          have hi := hiu
          have hu := inf_le_right (a := u) (b := n)
          rw [← Nat.cast_add, LengthSlice.eq.SubMin]
          have hin : (i : ℕ) + u ⊓ n ≤ n := by omega
          simp only [Nat.min_eq_left hin]
          omega
        rw [GetCast.eq.Get.of.Eq.fun.fun hsliceLen]
        have hidxU : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1) < u ⊓ n := by
          have hi := hiu
          have hu := inf_le_right (a := u) (b := n)
          have hge : (i : ℕ) ≤ (j : ℕ) := by omega
          omega
        change (Function.getSliceFin A[i] ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ), 1⟩) (Fin.cast hsliceLen.symm ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1), hidxU⟩) = A[i, j]
        have hidxSlice : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1) < Slice.length ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ), 1⟩ n := by
          rwa [hsliceLen]
        change Function.getSliceFin A[i] ⟨((i : ℕ) : ℤ), (((i : ℕ) + u ⊓ n : ℕ) : ℤ), 1⟩ ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1), hidxSlice⟩ = A[i, j]
        have hsliceIdx : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1) < ((i : ℕ) + u ⊓ n) ⊓ n - (i : ℕ) := by
          have hi := hiu
          have hu := inf_le_right (a := u) (b := n)
          have hin : (i : ℕ) + u ⊓ n ≤ n := by omega
          simp only [Nat.min_eq_left hin]
          omega
        have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
          (m := n) (n := (i : ℕ) + u ⊓ n) (j := (i : ℕ))
          (i := l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1))
          (α := ℝ) hsliceIdx A[i]
        simp only [GetElem.getElem] at hslice ⊢
        rw [hslice]
        congr 1
        apply Fin.ext
        dsimp only
        omega
      else
        rw [dite_eq_right hiu]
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
        have hcolApp : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1) <
            u ⊓ n - ((i : ℕ) - (n - u ⊓ n)) + ((i : ℕ) - (n - u ⊓ n)) := by omega
        have hcolLeft : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1) <
            u ⊓ n - ((i : ℕ) - (n - u ⊓ n)) := by omega
        rw [GetCast.eq.Get.of.Eq.fun.fun hApp]
        change (((cast (congrArg (fun k => Fin k → ℝ) hSlice)
            ((Function.getSliceFin A[(i : ℕ) - (n - u ⊓ n) + n - u ⊓ n]
              ⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩)) :
            Fin (u ⊓ n - ((i : ℕ) - (n - u ⊓ n))) → ℝ) ++ (0 : Fin ((i : ℕ) - (n - u ⊓ n)) → ℝ)) ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1), hcolApp⟩ :
            ℝ) = A i j
        rw [fin_append_get_mk _ _ hcolApp hcolLeft]
        rw [GetCast.eq.Get.of.Eq.fun.fun hSlice]
        simp only [hrow]
        have hidx : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1) <
            Slice.length ⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n := by
          rwa [hSlice]
        change (Function.getSliceFin A[i]
          ⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩)
          ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1), hidx⟩ = A i j
        rw [Eq.rec
          (motive := fun t e =>
            Function.getSliceFin A[i]
                ⟨(((i : ℕ) - (n - u ⊓ n) : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩
                ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1), hidx⟩ =
              Function.getSliceFin A[i] t
                ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1), e ▸ hidx⟩)
          rfl hs]
        have hsliceIdx : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1) <
            n ⊓ n - (i : ℕ) := by omega
        have hidx2 : l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1) <
            Slice.length ⟨((i : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n := by
          simpa only [LengthSlice.eq.SubMin] using hsliceIdx
        change Function.getSliceFin A[i]
          ⟨((i : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩
          ⟨l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1), hidx2⟩ = A[i, j]
        have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
          (m := n) (n := n) (j := (i : ℕ))
          (i := l ⊓ n + (j : ℕ) - (i : ℕ) - 1 - (l ⊓ n - 1))
          (α := ℝ) hsliceIdx A[i]
        simp only [GetElem.getElem] at hslice ⊢
        rw [hslice]
        congr 1
        apply Fin.ext
        dsimp only
        omega
  rw [AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add (l := l) (u := u) (z := z)]
  change (if (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ)) then A i j else 0) = _
  simp only [Matrix.of_apply, GetElem.getElem]
  split
  ·
    rename_i h
    exact (hget h).symm
  · rfl

/--
TensorFlow-safe formulation of the same compact band as `main`. With
\(l' = l \sqcap n\) and \(u' = u \sqcap n\), the torch partition keeps the
boundary rows \(l'-1\) and \(n-u'\) in the top blocks, so its bottom-left and
top-right stacks become empty when the window saturates the sequence. This
variant assigns those boundary rows to the bottom blocks, giving the four stack
heights \(l'-1\), \(n-l'+1\), \(n-u'+1\), and \(u'-1\); all are positive for
\(l,u,n \ge 2\), avoiding TensorFlow's empty-stack limitation.
-/
@[path]
private lemma tf
  [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (n - u ⊓ n + u ⊓ n = n) := ⟨Nat.sub_add_cancel inf_le_right⟩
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
  have : Fact (l ⊓ n - 1 + (n - (l ⊓ n - 1)) = n) := by
    refine ⟨?_⟩
    have := inf_le_right (a := l) (b := n)
    omega
  have : Fact (n - (u ⊓ n - 1) + (u ⊓ n - 1) = n) := by
    refine ⟨?_⟩
    have := inf_le_right (a := u) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - 1 - i : ℕ) : ℤ),
      ((l ⊓ n - 1 : ℕ)), 1⟩ (l ⊓ n + u ⊓ n - 1) = i) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    rw [LengthSlice.eq.SubMin]
    omega
  have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩
      (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      simp only [LengthSlice.eq.SubMin]
      omega
  have : Fact (Slice.length ⟨((l ⊓ n - 1 : ℕ)),
      ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩
      (l ⊓ n + u ⊓ n - 1) = u ⊓ n) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      rw [LengthSlice.eq.SubMin]
      omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - 1 : ℕ)),
      ((l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ) : ℤ), 1⟩
      (l ⊓ n + u ⊓ n - 1) = u ⊓ n - 1 - i) := by
    intro i
    refine ⟨?_⟩
    have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have := inf_le_right (a := u) (b := n)
    simp only [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (i + (n - i) = n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - (l ⊓ n - 1)),
      Fact (i + (l ⊓ n - 1) + (n - i - (l ⊓ n - 1)) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - (u ⊓ n - 1)),
      Fact (i + u ⊓ n + (n - i - u ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hu1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
    have := inf_le_right (a := u) (b := n)
    omega
  have : ∀ i : Fin (u ⊓ n - 1),
      Fact (n - (u ⊓ n - 1) + i + (u ⊓ n - 1 - i) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  let z : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1])
  A.band_part (l - 1) (u - 1) =
    (Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): ((l ⊓ n - 1 : ℕ))] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((z[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: ((l ⊓ n - 1 : ℕ))] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) + (Matrix.vstack
        ([i < n - (u ⊓ n - 1)]
          ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[((l ⊓ n - 1 : ℕ)): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
        ([i < u ⊓ n - 1]
          ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((z[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[((l ⊓ n - 1 : ℕ)): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n]) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z
  rw [main]
  rw [AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add (l := l) (u := u) (z := z)]
  exact Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) (z := z)


-- created on 2026-12-17
