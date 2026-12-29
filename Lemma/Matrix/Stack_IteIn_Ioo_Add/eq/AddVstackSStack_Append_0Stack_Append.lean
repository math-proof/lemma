import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.Set.In_Ioo.is.Lt.Lt
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
open Matrix List Vector Fin Set
open scoped Matrix
set_option maxHeartbeats 800000


@[path]
private lemma fin_append_get_mk {m q j : ℕ}
-- given
  (a : Fin m → α) (b : Fin q → α) (h : j < m + q) (h' : j < m) :
-- imply
  (a ++ b) ⟨j, h⟩ = a ⟨j, h'⟩ := by
-- proof
  change Fin.append a b ⟨j, h⟩ = a ⟨j, h'⟩
  rw [← Fin.castAdd_castLT q ⟨j, h⟩ h', Fin.append_left]
  rfl

@[path]
private lemma fin_append_get_right_mk {m q j : ℕ}
-- given
  (a : Fin m → α) (b : Fin q → α) (h : j < m + q) (h' : m ≤ j) :
-- imply
  (a ++ b) ⟨j, h⟩ = b ⟨j - m, by omega⟩ := by
-- proof
  change Fin.append a b ⟨j, h⟩ = b ⟨j - m, by omega⟩
  rw [← Fin.natAdd_subNat_cast (i := ⟨j, h⟩) h', Fin.append_right]
  rfl

set_option linter.unnecessarySeqFocus false in
/--
attribute generated:
- [path](?lemma=Matrix.Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append)
- [comm](?lemma=Matrix.AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add)
-/
@[path, comm]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
  {z : ℝ ^ (n × l ⊓ n + u ⊓ n - 1)} :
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
      ⟨((l ⊓ n - 1 - i : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ := by
      congr 1 <;> omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩
      (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hs : (⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ := by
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
        ⟨((l ⊓ n - 1 : ℕ)), ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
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
      ⟨((l ⊓ n - 1 : ℕ)), ((l ⊓ n + u ⊓ n - 1 - i : ℕ) : ℤ), 1⟩ := by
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
  ([i < n] [j < n]
    if hb : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ)) then
      z[i][l ⊓ n + (j : ℕ) - (i : ℕ) - 1]'(by simp only [Set.mem_Ioo] at hb; omega)
    else 0) =
    (Matrix.vstack
        ([i < l ⊓ n]
          (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
        ([i < n - l ⊓ n]
          ((0 : Fin (i + 1) → ℝ) ++ ((z[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
        ℝ ^ (n × n)) + (Matrix.vstack
          ([i < n - u ⊓ n]
            ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
          ([i < u ⊓ n]
            ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((z[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ) : Fin n → ℝ)) :
          ℝ ^ (n × n)) := by
-- proof
  intros
  ext i j
  simp only [Matrix.of_apply]
  symm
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
  if hb : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ)) then
    have hb' : (i : ℤ) - (l : ℤ) < (j : ℤ) ∧ (j : ℤ) < (i : ℤ) + (u : ℤ) :=
      (In_Ioo.is.Lt.Lt ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ))).mp hb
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
          simp only [_root_.add_zero, Pi.zero_apply]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
              ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 - i : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ := by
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
          simp only [_root_.add_zero, Pi.zero_apply]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
              ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 - i : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ := by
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
          simp only [_root_.zero_add, Pi.zero_apply, Fin.val_cast]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
              ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ)), ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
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
          simp only [_root_.zero_add, Pi.zero_apply, Fin.val_cast]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
              ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - ((i - (n - u ⊓ n) : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ)),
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
          simp only [_root_.add_zero, Pi.zero_apply, Fin.val_cast]
          have hs : (⟨(0 : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ := by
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
          simp only [_root_.add_zero, Pi.zero_apply, Fin.val_cast]
          have hs : (⟨(0 : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ := by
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
          simp only [_root_.zero_add, Pi.zero_apply, Fin.val_cast]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
              ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ)), ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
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
          simp only [_root_.zero_add, Pi.zero_apply, Fin.val_cast]
          have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
              ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - ((i - (n - u ⊓ n) : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ)),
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
    have hb' : ¬((i : ℤ) - (l : ℤ) < (j : ℤ) ∧ (j : ℤ) < (i : ℤ) + (u : ℤ)) :=
      fun h => hb ((In_Ioo.is.Lt.Lt ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ))).mpr h)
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
TensorFlow-safe formulation of the same band-mask four-block row partition as
the torch version in `main`. With \(l' = l \sqcap n\) and \(u' = u \sqcap n\),
the torch partition keeps the boundary rows \(l'-1\) and \(n-u'\) in the top
blocks, so its bottom-left and top-right stacks become empty when the window
saturates the sequence. This variant assigns those boundary rows to the bottom
blocks, giving the four stack heights \(l'-1\), \(n-l'+1\), \(n-u'+1\), and
\(u'-1\); all are positive for \(l,u,n \ge 2\), avoiding TensorFlow's
empty-stack limitation.
-/
@[path]
private lemma tf
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
  {z : ℝ ^ (n × l ⊓ n + u ⊓ n - 1)} :
-- imply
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
  ([i < n] [j < n]
    if hb : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ)) then
      z[i][l ⊓ n + (j : ℕ) - (i : ℕ) - 1]'(by simp only [Set.mem_Ioo] at hb; omega)
    else 0) =
    (Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): ((l ⊓ n - 1 : ℕ))] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((z[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: ((l ⊓ n - 1 : ℕ))] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ)) :
      ℝ ^ (n × n)) + (Matrix.vstack
        ([i < n - (u ⊓ n - 1)]
          ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[((l ⊓ n - 1 : ℕ)): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
        ([i < u ⊓ n - 1]
          ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((z[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[((l ⊓ n - 1 : ℕ)): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ)) :
        ℝ ^ (n × n)) := by
-- proof
  intros
  rw [main]
  have hL : l ⊓ n - 1 + (n - (l ⊓ n - 1)) = n := by
    have := inf_le_right (a := l) (b := n)
    omega
  have hR : n - (u ⊓ n - 1) + (u ⊓ n - 1) = n := by
    have := inf_le_right (a := u) (b := n)
    omega
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le inf_le_right),
    CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel inf_le_right),
    CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hL,
    CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hR]
  have hcast {p q : ℕ} (hp : p = q) (f : Fin p → ℝ) (j : Fin q) :
    (cast (congrArg (fun m => Fin m → ℝ) hp) f) j = f ⟨j, hp ▸ j.isLt⟩ := by
    subst hp
    rfl
  have happ {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) (k : Fin (a + b)) :
    (x ++ y) k = if h : k.val < a then x ⟨k.val, h⟩ else y ⟨k.val - a, by omega⟩ := by
    obtain ⟨kk, hk⟩ := k
    change Fin.append x y ⟨kk, hk⟩ = _
    split
    ·
      rename_i h
      conv_lhs => rw [← Fin.castAdd_castLT b ⟨kk, hk⟩ h, Fin.append_left]
      rfl
    ·
      rename_i h
      conv_lhs => rw [← Fin.natAdd_subNat_cast (i := ⟨kk, hk⟩) (Nat.le_of_not_gt h), Fin.append_right]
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
  have hidx0_lt {m nn ii : ℕ} (h_i : ii < nn ⊓ m) :
    ii < (⟨(0 : ℤ), (nn : ℤ), 1⟩ : Slice).length m := by
    change ii < (⟨((0 : ℕ) : ℤ), (nn : ℤ), 1⟩ : Slice).length m
    simpa only [LengthSlice.eq.SubMin, Nat.sub_zero] using h_i
  have hidx0 {m nn ii : ℕ} (h_i : ii < nn ⊓ m) :
    Slice.indices (⟨(0 : ℤ), (nn : ℤ), 1⟩ : Slice) m
      (⟨ii, hidx0_lt h_i⟩ : Fin _) =
      ⟨0 + ii, by have := inf_le_right (a := nn) (b := m); omega⟩ := by
    change Slice.indices (⟨((0 : ℕ) : ℤ), (nn : ℤ), 1⟩ : Slice) m
      (⟨ii, hidx0_lt h_i⟩ : Fin _) =
      ⟨0 + ii, by have := inf_le_right (a := nn) (b := m); omega⟩
    exact hidx (m := m) (jj := 0) (nn := nn) (ii := ii) h_i
  ext i j
  simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack,
    Matrix.of_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  have hn : 1 ≤ n := by have := j.isLt; omega
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  have hln1 : 1 ≤ l ⊓ n := le_inf hl1 hn
  have hun1 : 1 ≤ u ⊓ n := le_inf hu1 hn
  have hln_le : l ⊓ n ≤ n := inf_le_right
  have hun_le : u ⊓ n ≤ n := inf_le_right
  have hsBL : (⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ : Slice) =
      ⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ := by
    congr 1
    omega
  have hsTR : (⟨((l ⊓ n - 1 : ℕ)),
      ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ : Slice) =
      ⟨((l ⊓ n : ℕ) : ℤ) - 1,
        ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩ := by
    congr 1 <;> omega
  congr 1
  ·
    if h0 : (i : ℕ) < l ⊓ n - 1 then
      rw [dite_eq_left (by omega), dite_eq_left h0]
      rw [hcast (hp := by omega),
        hcast (hp := by omega)]
      simp only [happ]
      if hji : (j : ℕ) < (i : ℕ) then
        rw [dite_eq_left hji, dite_eq_left hji]
        have hs : (⟨↑(l ⊓ n) - 1 - (i : ℤ), ↑(l ⊓ n) - 1, 1⟩ : Slice) =
            ⟨↑(l ⊓ n - 1 - (i : ℕ)), ↑(l ⊓ n - 1), 1⟩ := by
          congr 1 <;> omega
        have hlenL : Slice.length (⟨↑(l ⊓ n) - 1 - (i : ℤ),
            ↑(l ⊓ n) - 1, 1⟩ : Slice) (l ⊓ n + u ⊓ n - 1) = (i : ℕ) := by
          rw [hs]
          simp only [LengthSlice.eq.SubMin]
          omega
        have hlenR : Slice.length (⟨↑(l ⊓ n - 1 - (i : ℕ)),
            ↑(l ⊓ n - 1), 1⟩ : Slice) (l ⊓ n + u ⊓ n - 1) = (i : ℕ) := by
          simp only [LengthSlice.eq.SubMin]
          omega
        rw [hcast (hp := hlenL), hcast (hp := hlenR)]
        unfold Function.getSliceFin
        rw [hindices hs]
        rfl
      else
        rw [dite_eq_right hji, dite_eq_right hji]
    else
      if h1 : (i : ℕ) < l ⊓ n then
        rw [dite_eq_left h1, dite_eq_right h0]
        obtain ⟨ii, hii⟩ := i
        dsimp only at h0 h1
        have hii_eq : ii = l ⊓ n - 1 := by omega
        subst ii
        dsimp only
        rw [hcast (hp := by omega),
          hcast (hp := by omega)]
        simp only [Fin.val_cast, Nat.sub_self, Nat.zero_add, Nat.sub_zero, happ]
        have hsL : (⟨↑(l ⊓ n) - 1 - ↑(l ⊓ n - 1),
            ↑(l ⊓ n) - 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ := by congr 1 <;> omega
        have hlenL : Slice.length ⟨↑(l ⊓ n) - 1 - ↑(l ⊓ n - 1),
            ↑(l ⊓ n) - 1, 1⟩ (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1 := by
          rw [hsL]; simp only [LengthSlice.eq.SubMin]; omega
        have hlenR : Slice.length (⟨(0 : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ : Slice)
          (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1 := by
          have hs0 : (⟨(0 : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ : Slice) =
              ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ)), 1⟩ := by congr 1
          rw [hs0]
          simp only [LengthSlice.eq.SubMin]
          omega
        if hji : (j : ℕ) < l ⊓ n - 1 then
          rw [dite_eq_left hji, dite_eq_left hji]
          rw [dite_eq_right (by omega : ¬ ((j : ℕ) < 0))]
          rw [hcast (hp := hlenL), hcast (hp := hlenR)]
          unfold Function.getSliceFin
          rw [hindices hsL]
          dsimp only
          rw [hidx (m := l ⊓ n + u ⊓ n - 1) (jj := 0) (nn := l ⊓ n - 1) (ii := j.val) (by omega)]
          try rw [hidx0 (m := l ⊓ n + u ⊓ n - 1) (nn := l ⊓ n - 1) (ii := j.val) (by omega)]
          apply congrArg₂ z
          ·
            refine Fin.ext ?_
            dsimp only
          ·
            refine Fin.ext ?_
            dsimp only
        else
          rw [dite_eq_right hji, dite_eq_right hji]
          simp
      else
        rw [dite_eq_right h1, dite_eq_right h0]
        rw [hcast (hp := by omega),
        hcast (hp := by omega)]
        have hlead : (i : ℕ) - l ⊓ n + 1 = (i : ℕ) - (l ⊓ n - 1) := by omega
        have hzL : (i : ℕ) - l ⊓ n + l ⊓ n = i := Nat.sub_add_cancel (by omega)
        have hzR : (i : ℕ) - (l ⊓ n - 1) + (l ⊓ n - 1) = i := Nat.sub_add_cancel (by omega)
        simp only [Fin.val_cast, hlead, hzL, hzR, happ]
        split_ifs <;> try omega
        all_goals try rfl
        have hlen : Slice.length (⟨(0 : ℤ), ↑(l ⊓ n) - 1, 1⟩ : Slice)
          (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1 := by
          change Slice.length (⟨((0 : ℕ) : ℤ), ↑(l ⊓ n) - 1, 1⟩ : Slice)
            (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1
          rw [hsBL.symm]
          simp only [LengthSlice.eq.SubMin]
          omega
        have hcast_arb {a b : ℕ} {e : (Fin a → ℝ) = (Fin b → ℝ)}
          (h : a = b) (f : Fin a → ℝ) (j : Fin b) :
            cast e f j = f ⟨j.val, by omega⟩ := by
          subst h
          rfl
        have hlenC : Slice.length (⟨(0 : ℤ), ↑(l ⊓ n - 1), 1⟩ : Slice)
          (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1 := by
          change Slice.length (⟨((0 : ℕ) : ℤ), ↑(l ⊓ n - 1), 1⟩ : Slice)
            (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1
          simp only [LengthSlice.eq.SubMin]
          omega
        rw [hcast_arb (h := hlen), hcast_arb (h := hlenC)]
        have hsBC : (⟨(0 : ℤ), ↑(l ⊓ n) - 1, 1⟩ : Slice) =
            ⟨(0 : ℤ), ↑(l ⊓ n - 1), 1⟩ := by
          congr 1; omega
        unfold Function.getSliceFin
        rw [hindices hsBC]
  ·
    if hiA : (i : ℕ) < n - u ⊓ n then
      rw [dite_eq_left hiA, dite_eq_left (by omega)]
      rw [hcast (hp := by omega),
        hcast (hp := by omega)]
      simp only [Fin.val_cast, happ]
      if hji : (j : ℕ) < (i : ℕ) + u ⊓ n then
        rw [dite_eq_left hji, dite_eq_left hji]
        if hji' : (j : ℕ) < (i : ℕ) then
          rw [dite_eq_left hji', dite_eq_left hji']
        else
          rw [dite_eq_right hji', dite_eq_right hji']
          have hlenM : Slice.length (⟨↑(l ⊓ n) - 1,
              ↑(l ⊓ n) + ↑(u ⊓ n) - 1, 1⟩ : Slice)
              (l ⊓ n + u ⊓ n - 1) = u ⊓ n := by
            rw [hsTR.symm]
            simp only [LengthSlice.eq.SubMin]
            omega
          have hlenT : Slice.length (⟨↑(l ⊓ n - 1),
              ↑(l ⊓ n + u ⊓ n - 1), 1⟩ : Slice)
              (l ⊓ n + u ⊓ n - 1) = u ⊓ n := by
            simp only [LengthSlice.eq.SubMin]
            omega
          rw [hcast (hp := hlenM), hcast (hp := hlenT)]
          unfold Function.getSliceFin
          rw [hindices hsTR.symm]
          rfl
      else
        rw [dite_eq_right hji, dite_eq_right hji]
    else
      if hiB : (i : ℕ) < n - (u ⊓ n - 1) then
        rw [dite_eq_right hiA, dite_eq_left hiB]
        obtain ⟨ii, hii⟩ := i
        dsimp only at hiA hiB
        have hi_eq : ii = n - u ⊓ n := by omega
        subst ii
        dsimp only
        rw [hcast (hp := by omega),
        hcast (hp := by omega)]
        simp only [Fin.val_cast, Nat.zero_add, Nat.sub_self, happ]
        split_ifs <;> try omega
        all_goals try rfl
        have hsT : (⟨↑(l ⊓ n) - 1,
            ↑(l ⊓ n) + ↑(u ⊓ n) - 1 - ↑(n - u ⊓ n - (n - u ⊓ n)),
            1⟩ : Slice) =
            ⟨↑(l ⊓ n) - 1, ↑(l ⊓ n) + ↑(u ⊓ n) - 1, 1⟩ := by
          congr 1
          omega
        have hsTopN : (⟨↑(l ⊓ n) - 1,
            ↑(l ⊓ n) + ↑(u ⊓ n) - 1, 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ)), ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
          congr 1 <;> omega
        have hsTN := hsT.trans hsTopN
        have hlenL : Slice.length ⟨↑(l ⊓ n) - 1,
            ↑(l ⊓ n) + ↑(u ⊓ n) - 1 - ↑(n - u ⊓ n - (n - u ⊓ n)),
            1⟩ (l ⊓ n + u ⊓ n - 1) =
            u ⊓ n - (n - u ⊓ n - (n - u ⊓ n)) := by
          rw [hsTN]
          simp only [LengthSlice.eq.SubMin]
          omega
        have hlenR : Slice.length ⟨↑(l ⊓ n) - 1,
            ↑(l ⊓ n) + ↑(u ⊓ n) - 1, 1⟩ (l ⊓ n + u ⊓ n - 1) = u ⊓ n := by
          rw [hsTopN]
          simp only [LengthSlice.eq.SubMin]
          omega
        rw [hcast (hp := hlenL),
          hcast (hp := by first | omega | (simp only [LengthSlice.eq.SubMin]; omega))]
        unfold Function.getSliceFin
        rw [hindices hsTN]
        dsimp only
        rw [hidx (m := l ⊓ n + u ⊓ n - 1) (jj := l ⊓ n - 1)
          (nn := l ⊓ n + u ⊓ n - 1) (ii := j.val - (n - u ⊓ n)) (by omega)]
        apply congrArg₂ z
        ·
          refine Fin.ext ?_
          dsimp only
        ·
          refine Fin.ext ?_
          dsimp only
      else
        rw [dite_eq_right hiA, dite_eq_right hiB]
        rw [hcast (hp := by omega),
        hcast (hp := by omega)]
        have hi_lt : (i : ℕ) < n := i.isLt
        have hT1 : n - (u ⊓ n - 1) = n - u ⊓ n + 1 := by omega
        have hrowL : (i : ℕ) - (n - u ⊓ n) + n - u ⊓ n = (i : ℕ) := by omega
        have hrowR : n - (u ⊓ n - 1) + ((i : ℕ) - (n - (u ⊓ n - 1))) = (i : ℕ) := by omega
        have hsL : (⟨↑(l ⊓ n) - 1,
            ↑(l ⊓ n) + ↑(u ⊓ n) - 1 - ↑((i : ℕ) - (n - u ⊓ n)), 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ)),
              ((l ⊓ n + u ⊓ n - 1 - ((i : ℕ) - (n - u ⊓ n)) : ℕ) : ℤ), 1⟩ := by
          congr 1 <;> omega
        have hsR : (⟨↑(l ⊓ n - 1),
            ↑(l ⊓ n + u ⊓ n - 1 - ((i : ℕ) - (n - (u ⊓ n - 1)) + 1)), 1⟩ : Slice) =
            ⟨((l ⊓ n - 1 : ℕ)),
              ((l ⊓ n + u ⊓ n - 1 - ((i : ℕ) - (n - u ⊓ n)) : ℕ) : ℤ), 1⟩ := by
          congr 1; omega
        have hlenL : Slice.length (⟨↑(l ⊓ n) - 1,
            ↑(l ⊓ n) + ↑(u ⊓ n) - 1 - ↑((i : ℕ) - (n - u ⊓ n)), 1⟩ : Slice)
            (l ⊓ n + u ⊓ n - 1) = u ⊓ n - ((i : ℕ) - (n - u ⊓ n)) := by
          rw [hsL]
          simp only [LengthSlice.eq.SubMin]
          omega
        have hlenR : Slice.length (⟨↑(l ⊓ n - 1),
            ↑(l ⊓ n + u ⊓ n - 1 - ((i : ℕ) - (n - (u ⊓ n - 1)) + 1)), 1⟩ : Slice)
            (l ⊓ n + u ⊓ n - 1) = u ⊓ n - 1 - ((i : ℕ) - (n - (u ⊓ n - 1))) := by
          rw [hsR]
          simp only [LengthSlice.eq.SubMin]
          omega
        simp only [Fin.val_cast, hrowL, hrowR, happ]
        split_ifs <;> try omega
        all_goals try rfl
        rw [hcast (hp := hlenL), hcast (hp := hlenR)]
        unfold Function.getSliceFin
        rw [hindices hsL, hindices hsR]


-- created on 2026-12-16
-- updated on 2026-12-17
