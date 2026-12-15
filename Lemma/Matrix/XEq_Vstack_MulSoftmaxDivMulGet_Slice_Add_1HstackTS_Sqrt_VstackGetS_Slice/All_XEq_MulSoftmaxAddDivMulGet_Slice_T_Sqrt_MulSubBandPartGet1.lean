import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Nat.FunctionNat
import Theorem.Matrix.EqGet.Type
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.LinearAlgebra.Matrix.FunSlice
import Lemma.Matrix.XEqMulSoftmaxAddDivMul_T_Sqrt_MulSub_1Infty_Stack_VecMulSoftmaxDivVecMul_TGet_Slice_Add
import Lemma.Vector.Sum_IteIn_Ico.eq.SumGetSlice
open Matrix Hyperreal Vector
open scoped Matrix
set_option maxHeartbeats 800000


private lemma sqrt_coe
-- given
  (d : ℕ) :
-- imply
  √(d : ℝ*) = ↑(√(d : ℝ)) := by
-- proof
  dsimp only [Root.sqrt]
  have hcoe : (d : ℝ*) = ↑(d : ℝ) := by
    norm_cast
  rw [hcoe]
  exact Filter.Germ.map_const _ (d : ℝ) Real.sqrt

private lemma score_coe
  {d_z : ℕ}
-- given
  (q k : Fin d_z → ℝ) :
-- imply
  (∑ a : Fin d_z, (q[a] : ℝ*) * (k[a] : ℝ*)) / √(d_z : ℝ*) =
    ↑((∑ a : Fin d_z, q[a] * k[a]) / √(d_z : ℝ)) := by
-- proof
  have hmul (a : Fin d_z) : (q[a] : ℝ*) * (k[a] : ℝ*) = ↑(q[a] * k[a]) :=
    (Hyperreal.coeRingHom.map_mul q[a] k[a]).symm
  have hsum :
    (∑ a : Fin d_z, (q[a] : ℝ*) * (k[a] : ℝ*)) = ↑(∑ a : Fin d_z, q[a] * k[a]) := by
    simp_rw [hmul]
    exact (map_sum Hyperreal.coeRingHom.toRingHom (fun a => q[a] * k[a]) Finset.univ).symm
  rw [hsum, sqrt_coe]
  exact (map_div₀ Hyperreal.coeRingHom.toRingHom _ _).symm

private lemma window_bound
  {n start t : ℕ}
-- given
  (hs : start ≤ n)
  (ht : t < n - start + 1) :
-- imply
  start + t < n + 1 := by
-- proof
  simpa [Nat.add_sub_of_le hs] using
    Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.le_of_lt_succ ht) start)

private lemma sum_window
  [AddCommMonoid M]
  {n start w : ℕ}
  {F : Fin (n + 1) → M}
-- given
  (hs : start ≤ n)
  (hw : w = n - start)
  (h0 : ∀ j : Fin (n + 1), ((j : ℕ) < start) → F[j] = 0) :
-- imply
  ∑ j : Fin (n + 1), F[j] =
    ∑ t : Fin (w + 1),
      F[start + (t : ℕ)]'
        (window_bound hs (Eq.mp (congrArg (fun x => (t : ℕ) < x + 1) hw) t.isLt)) := by
-- proof
  suffices hraw :
    ∑ j : Fin (n + 1), F[j] =
      ∑ t : Fin (n - start + 1),
        F[start + (t : ℕ)]'(window_bound hs t.isLt) by
    exact hraw.trans (Fintype.sum_equiv (finCongr (by rw [hw]))
      (fun t => F[start + (t : ℕ)]'(window_bound hs t.isLt))
      (fun t => F[start + (t : ℕ)]'
        (window_bound hs (Eq.mp (congrArg (fun x => (t : ℕ) < x + 1) hw) t.isLt)))
      (fun t => by simp))
  let s : Set (Fin (n + 1)) := {j | start ≤ (j : ℕ)}
  have hsum : ∑ j : Fin (n + 1), F[j] = ∑ j : s, F[(↑j : ℕ)]'j.1.isLt :=
    Finset.sum_congr_set s F (fun j => F[(↑j : ℕ)]'j.1.isLt) (fun _ _ => rfl)
      (fun j hj => h0 j (Nat.lt_of_not_le (by simpa [s] using hj)))
  let e : Fin (n - start + 1) ≃ s :=
    { toFun := fun t =>
        ⟨⟨start + (t : ℕ), window_bound hs t.isLt⟩, Nat.le_add_right _ _⟩
      invFun := fun j =>
        ⟨j.1.1 - start, by
          exact Nat.lt_succ_of_le
            (Nat.sub_le_sub_right (Nat.le_of_lt_succ j.1.isLt) start)⟩
      left_inv := fun t => by
        ext
        simp
      right_inv := fun j => by
        ext
        exact Nat.add_sub_of_le j.2 }
  have hcomp : ∑ j : s, F[(↑j : ℕ)]'j.1.isLt =
      ∑ t : Fin (n - start + 1), F[(↑(e t) : ℕ)]'(e t).1.isLt :=
    (Equiv.sum_comp e (fun j => F[(↑j : ℕ)]'j.1.isLt)).symm
  rw [hsum, hcomp]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1

private lemma fin_matrix_cast_apply
-- given
  (h : a = c)
  (A : α ^ [a, n])
  (i : Fin c)
  (j : Fin n) :
-- imply
  (h ▸ A) i j = A (Fin.cast h.symm i) j := by
-- proof
  subst h
  rfl

@[path]
private lemma main
  {l n d_z : ℕ}
  {Z : (k : ℕ) → ℝ ^ [k, d_z]}
  {Q K V : ℕ → Fin d_z → ℝ}
-- given
  (h : ∀ n,
    (Z n : ℝ* ^ [n, d_z]) ≈
      (((Q[:n] : ℝ ^ [n, d_z]) : ℝ* ^ [n, d_z]) *
          ((K[:n] : ℝ ^ [n, d_z]) : ℝ* ^ [n, d_z])ᵀ / √(d_z : ℝ*) +
        ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax *
        ((V[:n] : ℝ ^ [n, d_z]) : ℝ* ^ [n, d_z])) :
-- imply
  (Z (n + 1) : ℝ* ^ [n + 1, d_z]) ≈
    Matrix.vstack (Z n : ℝ* ^ [n, d_z])
      ((((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) *
              Matrix.hstack
                (((K[n - l:n] :
                      ℝ ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z]) :
                    ℝ* ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z])ᵀ)
                ((K[n:n + 1] :
                      ℝ ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z]) :
                    ℝ* ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z])ᵀ /
            √(d_z : ℝ*)).softmax *
        Matrix.vstack
          (((V[n - l:n] :
                ℝ ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z]) :
              ℝ* ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z]))
          ((V[n:n + 1] : ℝ ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z]) : ℝ* ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z])) := by
-- proof
  intro i a
  let raw (p q : ℕ) : ℝ :=
    (∑ b : Fin d_z, Q[p][b] * K[q][b]) / √(d_z : ℝ)
  let keep (u v : ℤ) : Bool :=
    decide (-↑l ≤ v - u ∧ v - u ≤ 0)
  let e (p q : ℕ) : ℝ :=
    if keep (p : ℤ) (q : ℤ) then Real.exp (raw p q) else 0
  let D (k : ℕ) (i : Fin k) : ℝ :=
    ∑ j : Fin k, e (i : ℕ) (j : ℕ)
  let ideal (k : ℕ) (i : Fin k) (a : Fin d_z) : ℝ* :=
    ∑ j : Fin k,
      ↑(e (i : ℕ) (j : ℕ)) / ↑(D k i) * (V[(j : ℕ)][a] : ℝ*)
  have attn_ok (k : ℕ) (i : Fin k) (a : Fin d_z) :
    (Z k : ℝ* ^ [k, d_z]) i a ≈ ideal k i a := by
    let Qk : ℝ ^ [k, d_z] := Q[:k]
    let Kk : ℝ ^ [k, d_z] := K[:k]
    let Vk : ℝ ^ [k, d_z] := V[:k]
    have hscoreM :
      ((Qk : ℝ* ^ [k, d_z]) * (Kk : ℝ* ^ [k, d_z])ᵀ / √(d_z : ℝ*)) =
        ↑(Qk * Kkᵀ / √(d_z : ℝ)) := by
      ext i j
      simp only [Qk, Kk, Matrix.div_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Function.getSlice, FunSlice.slice]
      rw [sqrt_coe]
      exact score_coe (fun b => Q[(i : ℕ)][b]) (fun b => K[(j : ℕ)][b])
    have ht := XEqMulSoftmaxAddDivMul_T_Sqrt_MulSub_1Infty_Stack_VecMulSoftmaxDivVecMul_TGet_Slice_Add
      (l := l) Qk Kk Vk
    dsimp only [Qk, Kk, Vk] at ht
    have hk := h k
    rw [show ((Q[:k] : ℝ ^ [k, d_z]) : ℝ* ^ [k, d_z]) =
      (Qk : ℝ* ^ [k, d_z]) from rfl] at hk
    rw [show ((K[:k] : ℝ ^ [k, d_z]) : ℝ* ^ [k, d_z]) =
      (Kk : ℝ* ^ [k, d_z]) from rfl] at hk
    rw [hscoreM] at hk
    refine (hk i a).trans ((ht i a).trans (XEq.of.Eq ?_))
    simp only [Matrix.of_apply]
    let x := Qk[i] ᵥ* Kk[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]ᵀ / √(d_z : ℝ)
    let Vs := Vk[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]
    change (↑((x.softmax ᵥ* Vs) a) : ℝ*) = ideal k i a
    have hsoft : (x.softmax ᵥ* Vs) a = (x.exp ᵥ* Vs / x.exp.sum) a := by
      unfold Function.softmax
      simp only [Function.exp, Matrix.vecMul, dotProduct, Function.sum,
        finsum_eq_sum_of_fintype]
      change (∑ j, (Exp.exp (x j) / (∑ j, Exp.exp (x j))) * Vs j a) =
        ((∑ j, Exp.exp (x j) * Vs j a) / (∑ j, Exp.exp (x j)))
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact div_mul_eq_mul_div₀ (Exp.exp (x j)) (Vs j a) (∑ j, Exp.exp (x j))
    rw [hsoft]
    simp only [x, Vs]
    let Eexp : ℝ ^ [k, k] := (Qk * Kkᵀ / √(d_z : ℝ)).exp
    have hvec :
      Function.exp (Qk[i] ᵥ* Kk[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]ᵀ /
          √(d_z : ℝ)) =
        Eexp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] := rfl
    rw [hvec]
    have hwin (j : Fin k) :
      (j : ℕ) ∈ Set.Ico ((i : ℕ) - l) ((i : ℕ) + 1) ↔
        keep ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = true := by
      simp only [Set.mem_Ico, keep, decide_eq_true_iff]
      have hi : (i : ℕ) < k := i.isLt
      have hj : (j : ℕ) < k := j.isLt
      omega
    have hscore (j : Fin k) :
      Eexp[i][j] = Real.exp (raw (i : ℕ) (j : ℕ)) := by
      show Real.exp ((Qk * Kkᵀ / √(d_z : ℝ)) i j) = _
      rw [Matrix.div_apply, Matrix.mul_apply]
      change Real.exp ((∑ b : Fin d_z, Qk i b * Kk j b) / √(d_z : ℝ)) = _
      congr 1
    have hV (j : Fin k) : Vk j a = V[(j : ℕ)][a] := by
      simp [Vk, Function.getSlice, FunSlice.slice]
    have hrow :
      (Eexp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] ᵥ*
          Function.getSliceFin Vk
            ⟨(((i : ℕ) - l : ℕ) : ℤ), (((i : ℕ) + 1 : ℕ) : ℤ), 1⟩ /
        Eexp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)].sum) a =
        Eexp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] ⬝ᵥ
        (Vkᵀ a)[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] /
        Eexp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)].sum := rfl
    rw [hrow]
    have hdot :
      Eexp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] ⬝ᵥ
        (Vkᵀ a)[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] =
        Function.sum (Function.getSliceFin
          (fun j : Fin k => Eexp[i][j] * Vk j a)
          ⟨(((i : ℕ) - l : ℕ) : ℤ), (((i : ℕ) + 1 : ℕ) : ℤ), 1⟩) := by
      simp only [dotProduct, Function.sum, finsum_eq_sum_of_fintype, Function.getSliceFin,
        Matrix.getElem_apply, Matrix.transpose_apply, GetElem.fin]
    have hnum :
      Eexp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] ⬝ᵥ
        (Vkᵀ a)[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] =
        ∑ j : Fin k, e (i : ℕ) (j : ℕ) * V[j][a] := by
      rw [hdot, ← Sum_IteIn_Ico.eq.SumGetSlice.fun
        (fun j : Fin k => Eexp[i][j] * Vk j a)
        ((i : ℕ) - l) ((i : ℕ) + 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (if (j : ℕ) ∈ Set.Ico ((i : ℕ) - l) ((i : ℕ) + 1) then Eexp[i][j] * Vk j a else 0) = _
      if hj : (j : ℕ) ∈ Set.Ico ((i : ℕ) - l) ((i : ℕ) + 1) then
        rw [ite_eq_left hj, hscore j, hV j]
        simp [e, (hwin j).mp hj]
      else
        rw [ite_eq_right hj]
        have hk : keep ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = false := by
          cases hkeep : keep ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) with
          | false => rfl
          | true => exact absurd ((hwin j).mpr hkeep) hj
        simp [e, hk]
    have hden :
      Eexp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)].sum = D k i := by
      rw [← Sum_IteIn_Ico.eq.SumGetSlice.fun Eexp[i]
        ((i : ℕ) - l) ((i : ℕ) + 1)]
      simp only [D]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (if (j : ℕ) ∈ Set.Ico ((i : ℕ) - l) ((i : ℕ) + 1) then Eexp[i][j] else 0) = _
      if hj : (j : ℕ) ∈ Set.Ico ((i : ℕ) - l) ((i : ℕ) + 1) then
        rw [ite_eq_left hj, hscore j]
        simp [e, (hwin j).mp hj]
      else
        rw [ite_eq_right hj]
        have hk : keep ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = false := by
          cases hkeep : keep ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) with
          | false => rfl
          | true => exact absurd ((hwin j).mpr hkeep) hj
        simp [e, hk]
    rw [hnum, hden]
    simp only [ideal]
    have hmap :
      (↑((∑ j : Fin k, e (i : ℕ) (j : ℕ) * V[j][a]) / D k i) : ℝ*) =
        (∑ j : Fin k, ↑(e (i : ℕ) (j : ℕ) * V[j][a])) / ↑(D k i) :=
      map_div₀ Hyperreal.coeRingHom.toRingHom _ _ |>.trans
        (congrArg (fun x => x / (↑(D k i) : ℝ*))
          (map_sum Hyperreal.coeRingHom.toRingHom _ Finset.univ))
    rw [hmap, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod : (↑(e (i : ℕ) (j : ℕ) * V[j][a]) : ℝ*) =
        ↑(e (i : ℕ) (j : ℕ)) * ↑(V[j][a] : ℝ) :=
      map_mul Hyperreal.coeRingHom.toRingHom
        (e (i : ℕ) (j : ℕ)) (V[j][a] : ℝ)
    have hVj : (V[j][a] : ℝ) = V[(j : ℕ)][a] := rfl
    rw [hVj] at hprod
    refine (congrArg (fun x => x / (↑(D k i) : ℝ*)) hprod).trans ?_
    rw [_root_.mul_comm (↑(e (i : ℕ) (j : ℕ)) : ℝ*)
      (↑(V[(j : ℕ)][a] : ℝ) : ℝ*), mul_div_assoc, _root_.mul_comm]
  let kT :=
    ((K[n:n + 1] :
        ℝ ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z]) :
      ℝ* ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z])ᵀ
  let KT :=
    ((K[n - l:n] :
        ℝ ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z]) :
      ℝ* ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z])ᵀ
  let block :=
    (((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) *
            Matrix.hstack KT kT / √(d_z : ℝ*)).softmax *
      Matrix.vstack
        (((V[n - l:n] :
              ℝ ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z]) :
            ℝ* ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z]))
        ((V[n:n + 1] : ℝ ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z]) : ℝ* ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z])
  if hlt : (i : ℕ) < n then
    have hcoe :
      (Z n : ℝ* ^ [n, d_z]) ⟨(i : ℕ), hlt⟩ a =
        (Z n ⟨(i : ℕ), hlt⟩ a : ℝ*) := by
      erw [Matrix.of_apply]
    have hblock :
      Matrix.vstack (Z n : ℝ* ^ [n, d_z]) block i a =
        (Z n ⟨(i : ℕ), hlt⟩ a : ℝ*) := by
      simp only [Matrix.vstack, Matrix.of_apply, dite_eq_left hlt]
    have hideal :
      ideal (n + 1) i a = ideal n ⟨(i : ℕ), hlt⟩ a := by
      have hlast : e (i : ℕ) n = 0 := by
        have hnot : keep ((i : ℕ) : ℤ) (n : ℤ) = false := by
          simp only [keep, decide_eq_false_iff_not]
          intro hc
          omega
        simp [e, hnot]
      have hD : D (n + 1) i = D n ⟨(i : ℕ), hlt⟩ := by
        simp only [D]
        rw [Fin.sum_univ_castSucc]
        simp [hlast, Fin.val_castSucc, Fin.val_last]
      simp only [ideal]
      rw [Fin.sum_univ_castSucc, hD]
      simp [hlast, Fin.val_castSucc, Fin.val_last]
    refine (attn_ok (n + 1) i a).trans ?_
    refine hideal.symm ▸ ?_
    exact (attn_ok n ⟨(i : ℕ), hlt⟩ a).symm.trans
      (XEq.of.Eq (hcoe.trans hblock.symm))
  else
    have hblock :
      Matrix.vstack (Z n : ℝ* ^ [n, d_z]) block i a =
        block ⟨0, by decide⟩ a := by
      rw [Matrix.vstack, Matrix.of_apply, dite_eq_right hlt]
      refine congrArg (fun j : Fin 1 => block j a) ?_
      ext
      have := hlt
      have := i.isLt
      omega
    have hi : (i : ℕ) = n := by
      have := i.isLt
      omega
    have hs : n - l ≤ n := by
      omega
    have hw : ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat) = n - (n - l) := by
      omega
    have hkeep_iff (j : Fin (n + 1)) :
      keep (n : ℤ) (j : ℤ) = true ↔ n - l ≤ (j : ℕ) := by
      simp only [keep, decide_eq_true_iff]
      have hj := j.isLt
      constructor
      ·
        intro hc
        omega
      ·
        intro hc
        omega
    let F (j : Fin (n + 1)) : ℝ* :=
      ↑(e (i : ℕ) (j : ℕ)) / ↑(D (n + 1) i) * (V[(j : ℕ)][a] : ℝ*)
    have hF0 (j : Fin (n + 1)) (hj : (j : ℕ) < n - l) : F[j]'j.isLt = 0 := by
      have hkf : keep (n : ℤ) (j : ℤ) = false := by
        cases hkj : keep (n : ℤ) (j : ℤ)
        ·
          rfl
        ·
          have := (hkeep_iff j).mp hkj
          omega
      simp [F, e, hkf, hi]
    have hsumF := sum_window (F := F) hs hw hF0
    have hDe :
      D (n + 1) i = ∑ t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat)), Real.exp (raw n (n - l + (t : ℕ))) := by
      simp only [D, hi]
      have h0e (j : Fin (n + 1)) (hj : (j : ℕ) < n - l) : e n (j : ℕ) = 0 := by
        have hkf : keep (n : ℤ) (j : ℤ) = false := by
          cases hkj : keep (n : ℤ) (j : ℤ)
          ·
            rfl
          ·
            have := (hkeep_iff j).mp hkj
            omega
        simp [e, hkf]
      have hsume : ∑ j : Fin (n + 1), e n (j : ℕ) =
          ∑ t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + 1),
            e n (n - l + (t : ℕ)) :=
        sum_window (F := fun j => e n (j : ℕ)) hs hw h0e
      rw [hsume]
      have hdim :
        ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + 1) =
          ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat +
            (((n : ℤ) + 1).toNat - (n : ℤ).toNat)) := by
        omega
      suffices ∑ t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + 1),
          Real.exp (raw n (n - l + (t : ℕ))) =
          ∑ t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat)),
            Real.exp (raw n (n - l + (t : ℕ))) by
        refine (Finset.sum_congr rfl fun t _ => ?_).trans this
        have hkt : keep (n : ℤ) (↑(n - l + (t : ℕ))) = true := by
          simp only [Nat.cast_add]
          exact (hkeep_iff ⟨n - l + (t : ℕ), by have := t.isLt; omega⟩).mpr
            (Nat.le_add_right _ _)
        simp only [e]
        rw [hkt]
        simp
      refine Fintype.sum_equiv (finCongr hdim)
        (fun t => Real.exp (raw n (n - l + (t : ℕ))))
        (fun t => Real.exp (raw n (n - l + (t : ℕ))))
        (fun t => ?_)
      simp [finCongr]
    have hkey (t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat))) (b : Fin d_z) :
      Matrix.hstack KT kT b t = (K[n - l + (t : ℕ)][b] : ℝ*) := by
      if ht : (t : ℕ) < ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat) then
        rw [Matrix.hstack, Matrix.of_apply, dite_eq_left ht]
        simp only [KT, Matrix.transpose_apply]
        conv_lhs =>
          simp [Matrix.of_apply, Matrix.ofFunSlice, Function.getSlice, FunSlice.slice]
        refine congrArg (fun j : ℕ => (K[j][b] : ℝ*)) ?_
        omega
      else
        have htw : (t : ℕ) = ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat) := by
          have := t.isLt
          omega
        rw [Matrix.hstack, Matrix.of_apply, dite_eq_right ht]
        simp only [kT, Matrix.transpose_apply]
        conv_lhs =>
          simp [Matrix.of_apply, Matrix.ofFunSlice, Function.getSlice, FunSlice.slice]
        refine congrArg (fun j : ℕ => (K[j][b] : ℝ*)) ?_
        omega
    have hscore (t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat))) :
      (((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) * Matrix.hstack KT kT / √(d_z : ℝ*)) ⟨0, by decide⟩ t =
        ↑(raw n (n - l + (t : ℕ))) := by
      have hq (b : Fin d_z) :
        ((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) ⟨0, by decide⟩ b =
          (Q[n][b] : ℝ*) := by
        simp only [Matrix.of_apply]
        rw [fin_matrix_cast_apply (Matrix.funSlice_singleton_length n)]
        simp [Matrix.ofFunSlice, Function.getSlice, FunSlice.slice]
      simp only [Matrix.mul_apply, Matrix.div_apply, hkey t, raw, hq]
      exact score_coe (fun b => Q[n][b]) (fun b => K[n - l + (t : ℕ)][b])
    have hexpScore (t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat))) :
      Exp.exp ((((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) * Matrix.hstack KT kT / √(d_z : ℝ*)) ⟨0, by decide⟩ t) =
        ↑(Real.exp (raw n (n - l + (t : ℕ)))) := by
      rw [hscore t, ExpOfReal.eq.OfRealExp]
      simp [Exp.exp]
    have hsumScore :
      (∑ t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat)),
          Exp.exp ((((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) * Matrix.hstack KT kT / √(d_z : ℝ*)) ⟨0, by decide⟩ t)) =
        ↑(D (n + 1) i) := by
      simp_rw [hexpScore]
      have hmap :=
        (map_sum Hyperreal.coeRingHom.toRingHom
          (fun t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat)) => Real.exp (raw n (n - l + (t : ℕ)))) Finset.univ).symm
      rwa [hDe]
    have hsm (t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat))) :
      ((((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) * Matrix.hstack KT kT / √(d_z : ℝ*)).softmax) ⟨0, by decide⟩ t =
        Exp.exp ((((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) * Matrix.hstack KT kT / √(d_z : ℝ*)) ⟨0, by decide⟩ t) /
          ∑ t' : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat)),
            Exp.exp ((((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) * Matrix.hstack KT kT / √(d_z : ℝ*)) ⟨0, by decide⟩ t') := by
      unfold Matrix.softmax
      simp only [Matrix.of_apply]
      unfold Function.softmax HDiv.hDiv instHDivFintypeFun Exp.exp instExpPi
      dsimp
      rw [Function.sum, finsum_eq_sum_of_fintype]
      unfold HDiv.hDiv Exp.exp
      rfl
    have hVw (t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat))) :
      Matrix.vstack
        (((V[n - l:n] :
            ℝ ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z]) :
          ℝ* ^ [(n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat, d_z]))
        ((V[n:n + 1] : ℝ ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z]) : ℝ* ^ [((n : ℤ) + 1).toNat - (n : ℤ).toNat, d_z]) t a =
        (V[n - l + (t : ℕ)][a] : ℝ*) := by
      if ht : (t : ℕ) < ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat) then
        rw [Matrix.vstack, Matrix.of_apply, dite_eq_left ht]
        conv_lhs =>
          simp [Matrix.ofFunSlice, Matrix.of_apply, Function.getSlice, FunSlice.slice]
        refine congrArg (fun j : ℕ => (V[j][a] : ℝ*)) ?_
        omega
      else
        have htw : (t : ℕ) = ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat) := by
          have := t.isLt
          omega
        rw [Matrix.vstack, Matrix.of_apply, dite_eq_right ht]
        conv_lhs =>
          simp [Matrix.ofFunSlice, Matrix.of_apply, Function.getSlice, FunSlice.slice]
        refine congrArg (fun j : ℕ => (V[j][a] : ℝ*)) ?_
        omega
    have hewin (t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat))) :
      e (i : ℕ) (n - l + (t : ℕ)) = Real.exp (raw n (n - l + (t : ℕ))) := by
      have hkt : keep ((i : ℕ) : ℤ) (↑(n - l + (t : ℕ))) = true := by
        rw [hi]
        simp only [Nat.cast_add]
        exact (hkeep_iff ⟨n - l + (t : ℕ), by have := t.isLt; omega⟩).mpr
          (Nat.le_add_right _ _)
      simp only [e]
      rw [hkt]
      simp [hi]
    have hterm (t : Fin ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + (((n : ℤ) + 1).toNat - (n : ℤ).toNat))) :
      F ⟨n - l + (t : ℕ), by have := t.isLt; omega⟩ =
        ((((Q[n:n + 1] : ℝ ^ [1, d_z]) : ℝ* ^ [1, d_z]) * Matrix.hstack KT kT / √(d_z : ℝ*)).softmax) ⟨0, by decide⟩ t *
          (V[n - l + (t : ℕ)][a] : ℝ*) := by
      simp only [F]
      rw [hewin t, hsm t, hexpScore t, hsumScore]
    refine (attn_ok (n + 1) i a).trans (XEq.of.Eq (Eq.trans ?_ hblock.symm))
    have hsumI : ideal (n + 1) i a = ∑ j : Fin (n + 1), F[j] := by
      simp [ideal, F]
    rw [hsumI, hsumF]
    have hdim :
      ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat + 1) =
        ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat +
          (((n : ℤ) + 1).toNat - (n : ℤ).toNat)) := by
      omega
    refine (Fintype.sum_equiv (finCongr hdim)
      (fun t => F ⟨n - l + (t : ℕ), by have := t.isLt; omega⟩)
      (fun t => F ⟨n - l + (t : ℕ), by have := t.isLt; omega⟩)
      (fun t => by simp [finCongr])).trans ?_
    simp only [block, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hVw t]
    exact hterm t


-- created on 2024-02-28
-- updated on 2026-12-14
