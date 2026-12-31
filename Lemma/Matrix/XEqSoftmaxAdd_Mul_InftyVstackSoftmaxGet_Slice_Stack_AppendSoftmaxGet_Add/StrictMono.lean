import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.CoeDep.FunctionFin_Function.Type.Matrix_Fin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Lemma.Matrix.XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Lemma.Vector.GetAppend.eq.Ite_Get
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.SoftmaxAdd.eq.Softmax
import Lemma.Vector.Sum_IteIn_Ico.eq.SumGetSlice
open Matrix Hyperreal Finset List Vector
open scoped Matrix


/--
For increasing positions, apply softmax to the visible prefix and pad with
zeros on the right. If no position precedes the query, the mask shifts
every logit equally and leaves the row softmax unchanged.
-/
@[path]
private lemma main
  [NeZero (m : ℕ)]
  {n : ℕ}
  {d : Fin m → Fin n}
-- given
  (h : StrictMono d)
  (A : ℝ ^ (n × m)) :
-- imply
  have : ∀ r : ℕ, Fact (Slice.length ⟨0, r, 1⟩ m + (m - r) = m) := by
    intro r
    refine ⟨?_⟩
    change Slice.length ⟨((0 : ℕ) : ℤ), r, 1⟩ m + (m - r) = m
    rw [LengthSlice.eq.SubMin]
    omega
  let r := (d[(0 : Fin m)] : ℕ) + 1
  have : Fact (Slice.length ⟨0, r, 1⟩ n = r) := by
    refine ⟨?_⟩
    change Slice.length ⟨((0 : ℕ) : ℤ), r, 1⟩ n = r
    rw [LengthSlice.eq.SubMin]
    omega
  have : Fact (r + (n - r) = n) := ⟨Nat.add_sub_of_le d[(0 : Fin m)].isLt⟩
  ((A : ℝ* ^ (n × m)) + (([i < n] [j < m] Bool.toNat (d[j] < i) : ℝ* ^ (n × m)) - (𝟙[n, m] : ℝ* ^ (n × m))) * ∞).softmax ≈
    (↑(Matrix.vstack
      (A[:r] : ℝ ^ (r × m)).softmax
      ([i < n - r] ((A[i + r]'(by omega))[:({j : Fin m | (d[j] : ℕ) < i + r} : Finset _).card].softmax ++ (0 : Fin (m - ({j : Fin m | (d[j] : ℕ) < i + r} : Finset _).card) → ℝ) : Fin m → ℝ)) :
      ℝ ^ (n × m)) : ℝ* ^ (n × m)) := by
-- proof
  intro hlen r htop hr i j
  let k : Fin n → ℕ := [i < n] (univ.filter fun j : Fin m => d[j] < i).card
  let F := fun a : Fin n => A[a].softmax
  let G := fun a : Fin n => (A[a][:k[a]].softmax ++ (0 : Fin (m - k[a]) → ℝ) : Fin m → ℝ)
  have hsplit :
    (Matrix.vstack
      (A[:r] : ℝ ^ (r × m)).softmax
      ([a < n - r] G ⟨a.val + r, by omega⟩) : ℝ ^ (n × m)) i j =
    (if i ≤ d[(0 : Fin m)] then F i else G i) j := by
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hr.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hi : i ≤ d[(0 : Fin m)] then
      rw [dite_eq_left (by omega), ite_eq_left hi]
      change Function.softmax ((A[:r] : ℝ ^ (r × m)) ⟨i.val, by omega⟩) j = Function.softmax A[i] j
      apply congrArg (fun x : Fin m → ℝ => x.softmax j)
      refine (GetCast.eq.Get.of.Eq.fun htop.out (Function.getSliceFin A ⟨0, r, 1⟩) ⟨i.val, by omega⟩).trans ?_
      have hx := GetGetSlice.eq.Get_Add.of.GtSubMin.fun (j := 0) (n := r) (i := i.val)
        (m := n) (by omega) A
      simpa [GetElem.getElem] using hx
    else
      rw [dite_eq_right (by omega), ite_eq_right hi]
      apply congrArg (fun a => G a j)
      apply Fin.ext
      exact Nat.sub_add_cancel (by omega : r ≤ i.val)
  let Ξ : Bool ^ (n × m) := [i < n] [j < m] (d[j] < i)
  let B : Bool ^ (n × m) := [_ < n] [k < m] decide (d[k] < i ∨ i ≤ d[(0 : Fin m)])
  have hb : ∀ r : Fin n, ∃ k : Fin m, B[r][k] := by
    exact fun _ => ⟨0, decide_eq_true (lt_or_ge d[(0 : Fin m)] i)⟩
  have hs := XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get A hb i j
  have hbr :
    ((A : ℝ* ^ (n × m)) - ((𝟙[n, m] : ℝ* ^ (n × m)) - (B : ℝ* ^ (n × m))) * ∞) =
      ((A : ℝ* ^ (n × m)) + ((B : ℝ* ^ (n × m)) - (𝟙[n, m] : ℝ* ^ (n × m))) * ∞) := by
    ext i j
    change (A : ℝ* ^ (n × m)) i j - ((𝟙[n, m] : ℝ* ^ (n × m)) - (B : ℝ* ^ (n × m))) i j * ∞ =
      (A : ℝ* ^ (n × m)) i j + ((B : ℝ* ^ (n × m)) - (𝟙[n, m] : ℝ* ^ (n × m))) i j * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  rw [hbr] at hs
  let S := fun b : Fin m → Bool => (fun k => (A i k : ℝ*) + (((b k).toNat : ℝ*) - ↑(1 : ℕ)) * ∞).softmax
  let E := fun b : Fin m → Bool => fun k => A.exp i k * ((b k).toNat : ℝ)
  change S (B i) j ≈ ↑(E (B i) j / (E (B i)).sum) at hs
  refine Eq.mpr (congrArg (fun x : ℝ => S (Ξ i) j ≈ ↑x) hsplit) ?_
  dsimp only [F, G]
  if hi : i ≤ d[(0 : Fin m)] then
    have hΞ : Ξ i = fun _ => false := by
      funext k
      exact decide_eq_false (not_lt.mpr (hi.trans (h.monotone (Fin.zero_le k))))
    have hB : B i = fun _ => true := by
      funext k
      exact decide_eq_true (Or.inr hi : d[k] < i ∨ i ≤ d[(0 : Fin m)])
    rw [hΞ, ite_eq_left hi]
    rw [hB] at hs
    simp only [S, E, Bool.toNat_true, Bool.toNat_false, Nat.cast_zero, Nat.cast_one, sub_self,
      MulZeroClass.zero_mul, _root_.add_zero, _root_.mul_one] at hs ⊢
    change ((fun k => (A i k : ℝ*)) + (0 - 1 : ℝ*) * ∞).softmax j ≈ _
    rwa [SoftmaxAdd.eq.Softmax.fun (fun k => (A i k : ℝ*)) ((0 - 1) * ∞)]
  else
    have hB : B i = Ξ i := by
      funext k
      simp only [GetElem.getElem] at hi
      simp [B, Ξ, hi, GetElem.getElem]
    rw [hB] at hs
    rw [ite_eq_right hi]
    have hp (a : Fin m) : d[a] < i ↔ a.val < k[i] := by
      change d[a] < i ↔ a.val < (univ.filter fun b : Fin m => d[b] < i).card
      constructor
      ·
        intro ha
        have hc : Finset.Iic a ⊆ univ.filter fun b : Fin m => d[b] < i := by
          intro b hb
          exact Finset.mem_filter.mpr ⟨mem_univ _, (h.monotone (Finset.mem_Iic.mp hb)).trans_lt ha⟩
        simpa using card_le_card hc
      ·
        contrapose!
        intro ha
        have hc : univ.filter (fun b : Fin m => d[b] < i) ⊆ Finset.Iio a := by
          intro b hb
          exact Finset.mem_Iio.mpr <| h.lt_iff_lt.mp ((Finset.mem_filter.mp hb).2.trans_le ha)
        simpa using card_le_card hc
    have he (a : Fin m) : E (Ξ i) a = if a.val < k[i] then A.exp i a else 0 := by
      simp only [E, Ξ, Matrix.of_apply, hp]
      split <;> rename_i ha <;> simp only [ha, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, MulZeroClass.mul_zero, _root_.mul_one]
    have hsum : (E (Ξ i)).sum = (A.exp i)[:k[i]].sum := by
      rw [Function.sum, finsum_eq_sum_of_fintype]
      refine Eq.trans ?_ (Sum_IteIn_Ico.eq.SumGetSlice.fun (A.exp i) 0 k[i])
      apply Finset.sum_congr rfl
      intro a _
      simpa [Set.mem_Ico] using he a
    rw [hsum, he] at hs
    erw [GetCast.eq.Get.of.Eq.fun (hlen k[i]).out, GetAppend.eq.Ite_Get.fun]
    have hj : j.val < (⟨0, k[i], 1⟩ : Slice).length m ↔ j.val < k[i] := by
      change j.val < (⟨((0 : ℕ) : ℤ), k[i], 1⟩ : Slice).length m ↔ _
      rw [LengthSlice.eq.SubMin]
      omega
    simp only [Fin.val_cast]
    split
    ·
      rename_i hj'
      rw [ite_eq_left (hj.mp hj')] at hs
      have hx := GetGetSlice.eq.Get_Add.of.GtSubMin.fun (j := 0) (n := k[i]) (i := j.val)
        (m := m) (by have := hj.mp hj'; omega) A[i]
      have hx' : A[i][:k[i]] ⟨j.val, hj'⟩ = A[i][j] := by
        simpa [GetElem.getElem] using hx
      change S (Ξ i) j ≈ ↑(Real.exp (A[i][:k[i]] ⟨j.val, hj'⟩) / (A.exp i)[:k[i]].sum)
      rwa [hx']
    ·
      rename_i hj'
      rwa [ite_eq_right (mt hj.mpr hj'), zero_div] at hs


-- created on 2022-04-26
-- updated on 2026-12-25
