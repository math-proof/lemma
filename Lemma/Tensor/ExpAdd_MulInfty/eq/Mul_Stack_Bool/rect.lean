import Lemma.Hyperreal.InfiniteNeg.is.XEqExp_0
import Lemma.Hyperreal.InfinitePos.is.InfiniteNegSub
import Lemma.Hyperreal.InfinitePosInfty
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataSub.eq.SubDataS
import Lemma.Tensor.EqGet1_1
import Lemma.Tensor.EqHeadData
import Lemma.Tensor.GetExp.eq.ExpGet
import Lemma.Tensor.GetMap.eq.MapGet
import Lemma.Tensor.GetMul.eq.MulGet
import Lemma.Tensor.GetSub.eq.SubGetS
import Lemma.Tensor.XEq.is.All_XEqGetS.of.GtLength_0
import Lemma.Vector.GetExp.eq.ExpGet
import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Vector.GetSub.eq.SubGetS
open Hyperreal Tensor Vector
set_option maxHeartbeats 500000


@[path]
private lemma main
  {n m : ℕ}
-- given
  (p : Fin n → Fin m → Bool)
  (A : Tensor ℝ [n, m]) :
-- imply
  let Ξ : Tensor ℝ* [n, m] := [i < n] [j < m] (Bool.toNat (p i j))
  let A : Tensor ℝ* [n, m] := A
  Exp.exp (A + (Ξ - 1) * ∞) ≈ Exp.exp A * Ξ := by
-- proof
  intro Ξ A'
  apply XEq.of.All_XEqGetS.GtLength_0 (h := by simp)
  intro i
  apply XEq.of.All_XEqGetS.GtLength_0 (h := by simp)
  intro j
  simp
  have := Tensor.GetExp.eq.ExpGet.fin (X := A' + (Ξ - 1) * ∞) ⟨i, by simp [Tensor.length]⟩
  simp at this
  rw [this]
  have := Tensor.GetExp.eq.ExpGet.fin (X := (A' + (Ξ - 1) * ∞).get i) ⟨j, by simpa [Tensor.length] using j.isLt⟩
  simp at this
  erw [this]
  simp [Ξ]
  apply XEq.of.XEqDataS
  erw [DataExp.eq.ExpData]
  rw [Tensor.GetAdd.eq.AddGetS.fin]
  erw [Tensor.GetAdd.eq.AddGetS.fin]
  have hi : ↑i < n := i.isLt
  have hj : ↑j < m := j.isLt
  erw [congrArg Tensor.data
    (congrArg (fun X => X.get ⟨↑j, hj⟩)
      (GetMul.eq.MulGetS.fin
        (Exp.exp A')
        ([i < n] [j < m] ↑(p i j).toNat)
        ⟨↑i, hi⟩))]
  erw [congrArg Tensor.data
    (GetMul.eq.MulGetS.fin
      ((Exp.exp A').get ⟨↑i, hi⟩)
      (([i < n] [j < m] ↑(p i j).toNat).get ⟨↑i, hi⟩)
      ⟨↑j, hj⟩)]
  let mask : Tensor ℝ* [n, m] := [i < n] [j < m] ((p i j).toNat : Tensor ℝ* [])
  have hmul0 : ((mask - 1) * ω).get ⟨↑i, hi⟩ = (mask - 1).get ⟨↑i, hi⟩ * ω := by
    convert GetMul.eq.MulGet.scalar.fin (mask - 1) ω ⟨↑i, hi⟩
    ·
      rfl
    ·
      rfl
  refine
    (congrArg
      (fun t => Exp.exp ((A'.get i).get ⟨↑j, hj⟩ + t).data)
      ((congrArg (fun X : Tensor ℝ* [m] => X.get ⟨↑j, hj⟩) hmul0).trans
        (GetMul.eq.MulGet.scalar.fin ((mask - 1).get ⟨↑i, hi⟩) ω ⟨↑j, hj⟩))) ▸ ?_
  have hE₁ := GetExp.eq.ExpGet.fin (X := A') ⟨↑i, hi⟩
  simp at hE₁
  have hE₂ := GetExp.eq.ExpGet.fin (X := A'.get ⟨↑i, hi⟩) ⟨↑j, hj⟩
  simp at hE₂
  refine
    (congrArg Tensor.data
      (congrArg
        (fun x : Tensor ℝ* [] =>
          x * (([i < n] [j < m] ↑(p i j).toNat).get ⟨↑i, hi⟩).get ⟨↑j, hj⟩)
        (hE₁.symm ▸ hE₂))).symm ▸ ?_
  have hmsk :
    (mask.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ = ((p i j).toNat : Tensor ℝ* []) := by
    apply Eq.trans (b := ([j < m] ((p ⟨↑i, hi⟩ j).toNat : Tensor ℝ* [])).get ⟨↑j, hj⟩)
    ·
      apply congrArg (fun X : Tensor ℝ* [m] => X.get ⟨↑j, hj⟩)
      apply EqGetStack.fin (fun i : Fin n => [j < m] ((p i j).toNat : Tensor ℝ* [])) ⟨↑i, hi⟩
    apply Eq.trans
    ·
      apply EqGetStack.fin (fun j : Fin m => ((p ⟨↑i, hi⟩ j).toNat : Tensor ℝ* [])) ⟨↑j, hj⟩
    congr 1
  apply @Vector.XEq.of.All_XEqGetS.fin
  intro k
  fin_cases k
  rw [Vector.GetExp.eq.ExpGet.fin]
  erw [DataAdd.eq.AddDataS]
  erw [Vector.GetAdd.eq.AddGetS.fin]
  erw [DataMul.eq.MulData]
  erw [Vector.GetMul.eq.MulGet.fin]
  erw [DataMul.eq.MulDataS]
  erw [Vector.GetMul.eq.MulGetS.fin]
  erw [DataExp.eq.ExpData]
  erw [Vector.GetExp.eq.ExpGet.fin]
  have hA :
    ((A'.get i).get ⟨↑j, hj⟩).data.get ⟨0, Nat.zero_lt_one⟩ =
      ((A'.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩).data.get ⟨0, Nat.zero_lt_one⟩ := by
    apply congrArg (fun t : Tensor ℝ* [] => t.data.get ⟨0, Nat.zero_lt_one⟩)
    congr 1
  refine
    (congrArg₂ (fun a b => Exp.exp (a + b * ω)) hA
      (congrArg (fun t : Tensor ℝ* [] => t.data.get ⟨0, Nat.zero_lt_one⟩)
        (((congrArg (fun X : Tensor ℝ* [m] => X.get ⟨↑j, hj⟩)
            ((GetSub.eq.SubGetS.fin mask (1 : Tensor ℝ* [n, m]) ⟨↑i, hi⟩).trans
              (congrArg (fun t => mask.get ⟨↑i, hi⟩ - t)
                (EqGet1_1.fin (i := ⟨↑i, hi⟩) (s := [n, m]) (α := ℝ*))))).trans
          ((GetSub.eq.SubGetS.fin (mask.get ⟨↑i, hi⟩) (1 : Tensor ℝ* [m]) ⟨↑j, hj⟩).trans
            (congrArg (fun t => (mask.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ - t)
              (EqGet1_1.fin (i := ⟨↑j, hj⟩) (s := [m]) (α := ℝ*))))).trans
          (congrArg (fun t : Tensor ℝ* [] => Sub.sub t (1 : Tensor ℝ* [])) hmsk)))) ▸ ?_
  refine
    (congrArg₂ (fun a b => Exp.exp a * b) hA
      (congrArg (fun t : Tensor ℝ* [] => t.data.get ⟨0, Nat.zero_lt_one⟩) hmsk)).symm ▸ ?_
  erw [DataSub.eq.SubDataS]
  erw [Vector.GetSub.eq.SubGetS.fin]
  erw [EqData1'1]
  erw [List.EqGet__1.fin]
  if h : p i j then
    have hcast :
      (↑(p i j).toNat : Tensor ℝ* []).data.get ⟨0, Nat.zero_lt_one⟩ = ((1 : ℕ) : ℝ*) :=
      (congrArg (fun n : ℕ => (n : Tensor ℝ* []).data.get ⟨0, Nat.zero_lt_one⟩)
        (by simp [h])).trans
        ((Vector.Get_0.eq.Head.fin ((1 : ℕ) : Tensor ℝ* []).data).trans (EqHeadData.nat (1 : ℕ)))
    refine
      (congrArg
        (fun t : ℝ* =>
          Exp.exp
            (((A'.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩).data.get ⟨0, Nat.zero_lt_one⟩ + (t - 1) * ω))
        hcast) ▸ ?_
    refine
      (congrArg
        (fun t : ℝ* =>
          Exp.exp (((A'.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩).data.get ⟨0, Nat.zero_lt_one⟩) * t)
        hcast) ▸ ?_
    apply XEq.of.Eq
    simp
  else
    have hcast :
      (↑(p i j).toNat : Tensor ℝ* []).data.get ⟨0, Nat.zero_lt_one⟩ = ((0 : ℕ) : ℝ*) :=
      (congrArg (fun n : ℕ => (n : Tensor ℝ* []).data.get ⟨0, Nat.zero_lt_one⟩)
        (by simp [h])).trans
        ((Vector.Get_0.eq.Head.fin ((0 : ℕ) : Tensor ℝ* []).data).trans (EqHeadData.nat (0 : ℕ)))
    refine congrArg (fun t : ℝ* => Exp.exp (((A'.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩).data.get ⟨0, Nat.zero_lt_one⟩ + (t - 1) * ω)) hcast ▸ ?_
    refine congrArg (fun t : ℝ* => Exp.exp (((A'.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩).data.get ⟨0, Nat.zero_lt_one⟩) * t) hcast ▸ ?_
    simp
    rw [Int.Add_Neg.eq.Sub]
    apply XEqExp_0.of.InfiniteNeg
    refine
      (congrArg (fun t => t - ω)
        (((congrArg (fun t : Tensor ℝ* [m] => (t.get ⟨↑j, hj⟩).data.get ⟨0, Nat.zero_lt_one⟩)
            (Tensor.GetMap.eq.MapGet.fin (X := A) Hyperreal.ofReal ⟨↑i, hi⟩)).trans
          (congrArg (fun t : Tensor ℝ* [] => t.data.get ⟨0, Nat.zero_lt_one⟩)
            (Tensor.GetMap.eq.MapGet.fin (X := A.get ⟨↑i, hi⟩) Hyperreal.ofReal ⟨↑j, hj⟩))).trans
          (GetMap.eq.UFnGet
            ((A.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩).data
            Hyperreal.ofReal
            ⟨0, Nat.zero_lt_one⟩))) ▸ ?_
    apply InfiniteNegSub.of.InfinitePos _ InfinitePosInfty

@[path]
private lemma ndarray
  {n m : ℕ}
-- given
  (p : Fin n → Fin m → Bool)
  (A : NDArray ℝ [n, m]) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] (Bool.toNat (p i j))
  let A : NDArray ℝ* [n, m] := A
  Exp.exp (A + (Ξ - 1) * ∞) ≈ Exp.exp A * Ξ := by
-- proof
  intro Ξ A'
  apply XEq.of.All_XEqGetS.GtLength_0.ndarray (h := by simp)
  intro i
  apply XEq.of.All_XEqGetS.GtLength_0.ndarray (h := by simp)
  intro j
  simp
  have h1 := GetExp.eq.ExpGet.ndarray (X := A' + (Ξ - 1) * ∞) ⟨i, by simp [NDArray.length]⟩
  simp only [GetElem.getElem] at h1
  rw [h1]
  have h2 := GetExp.eq.ExpGet.ndarray
    (X := (A' + (Ξ - 1) * ∞).get ⟨i, by simp [NDArray.length]⟩)
    ⟨j, by simpa [NDArray.length] using j.isLt⟩
  simp only [GetElem.getElem] at h2
  erw [h2]
  simp [Ξ]
  apply XEq.of.XEqDataS.ndarray
  erw [DataExp.eq.ExpData.ndarray]
  have hi : ↑i < n := i.isLt
  have hj : ↑j < m := j.isLt
  have h_add_i : (A' + (Ξ - 1) * ∞).get ⟨↑i, hi⟩ =
      A'.get ⟨↑i, hi⟩ + ((Ξ - 1) * ∞).get ⟨↑i, hi⟩ := rfl
  rw [h_add_i]
  have h_add_j :
    (A'.get ⟨↑i, hi⟩ + ((Ξ - 1) * ∞).get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ =
      (A'.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ + (((Ξ - 1) * ∞).get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ := rfl
  erw [h_add_j]
  have h_mul_i :
    (Exp.exp A' * [i:n][j:m]↑(p i j).toNat).get ⟨↑i, hi⟩ =
      (Exp.exp A').get ⟨↑i, hi⟩ * ([i:n][j:m]↑(p i j).toNat).get ⟨↑i, hi⟩ := rfl
  erw [h_mul_i]
  have h_mul_j :
    ((Exp.exp A').get ⟨↑i, hi⟩ * ([i:n][j:m]↑(p i j).toNat).get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ =
      ((Exp.exp A').get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ * (([i:n][j:m]↑(p i j).toNat).get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ := rfl
  erw [h_mul_j]
  let mask : NDArray ℝ* [n, m] := [i : n] [j : m] ((p i j).toNat : NDArray ℝ* [])
  have hmul0 : ((mask - 1) * ω).get ⟨↑i, hi⟩ = (mask - 1).get ⟨↑i, hi⟩ * ω := by
    rfl
  have hmul1 : ((mask - 1).get ⟨↑i, hi⟩ * ω).get ⟨↑j, hj⟩ =
      ((mask - 1).get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ * ω := by
    rfl
  refine
    (congrArg
      (fun t => Exp.exp ((A'.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ + t).data)
      ((congrArg (fun X : NDArray ℝ* [m] => X.get ⟨↑j, hj⟩) hmul0).trans hmul1)) ▸ ?_
  have hE₁ : (Exp.exp A').get ⟨↑i, hi⟩ = Exp.exp (A'.get ⟨↑i, hi⟩) := rfl
  have hE₂ : (Exp.exp (A'.get ⟨↑i, hi⟩)).get ⟨↑j, hj⟩ =
      Exp.exp ((A'.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩) := rfl
  refine
    (congrArg NDArray.data
      (congrArg
        (fun x : NDArray ℝ* [] =>
          x * (([i:n][j:m]↑(p i j).toNat).get ⟨↑i, hi⟩).get ⟨↑j, hj⟩)
        (hE₁.symm ▸ hE₂))).symm ▸ ?_
  have hmsk :
    (mask.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ = ((p i j).toNat : NDArray ℝ* []) := by
    apply Eq.trans (b := ([j : m] ((p ⟨↑i, hi⟩ j).toNat : NDArray ℝ* [])).get ⟨↑j, hj⟩)
    ·
      apply congrArg (fun X : NDArray ℝ* [m] => X.get ⟨↑j, hj⟩)
      simpa only [mask, GetElem.getElem, List.tail_cons] using
        EqGetStack.ndarray
          (f := fun i : Fin n => [j : m] ((p i j).toNat : NDArray ℝ* [])) ⟨↑i, hi⟩
    apply Eq.trans
    ·
      simpa only [GetElem.getElem, List.tail_cons] using
        EqGetStack.ndarray
          (f := fun j : Fin m => ((p ⟨↑i, hi⟩ j).toNat : NDArray ℝ* [])) ⟨↑j, hj⟩
    congr 1
  have hsub : ((mask - 1).get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ =
      (mask.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ - 1 := rfl
  have hmul :
    (((mask - 1) * ω).get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ =
      ((mask.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩ - 1) * ω := by
    apply Eq.trans
    · exact congrArg (fun X : NDArray ℝ* [m] => X.get ⟨↑j, hj⟩) hmul0
    exact hmul1.trans (congrArg (fun t : NDArray ℝ* [] => t * ω) hsub)
  erw [hmul]
  intro k
  fin_cases k
  simp only [Exp.exp, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul, Mul.mul]
  simp only [mask] at hmsk ⊢
  rw [hmsk]
  let av : ℝ* := ((A'.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩).data ⟨0, Nat.zero_lt_one⟩
  let cv : ℝ* := (↑(p i j).toNat : NDArray ℝ* []).data ⟨0, Nat.zero_lt_one⟩
  change Exp.exp (av + (cv - 1) * ω) ≈ Exp.exp av * cv
  if h : p i j then
    have hcast : cv = ((1 : ℕ) : ℝ*) := by
      dsimp [cv]
      rw [show (p i j).toNat = 1 by simp [h]]
      rfl
    refine congrArg (fun t : ℝ* => Exp.exp (av + (t - 1) * ω)) hcast ▸ ?_
    refine congrArg (fun t : ℝ* => Exp.exp av * t) hcast ▸ ?_
    apply XEq.of.Eq
    simp
  else
    have hcast : cv = ((0 : ℕ) : ℝ*) := by
      dsimp [cv]
      rw [show (p i j).toNat = 0 by simp [h]]
      rfl
    refine congrArg (fun t : ℝ* => Exp.exp (av + (t - 1) * ω)) hcast ▸ ?_
    refine congrArg (fun t : ℝ* => Exp.exp av * t) hcast ▸ ?_
    simp
    rw [Int.Add_Neg.eq.Sub]
    apply XEqExp_0.of.InfiniteNeg
    have hAcast :
      av = Hyperreal.ofReal
        (((A.get ⟨↑i, hi⟩).get ⟨↑j, hj⟩).data ⟨0, Nat.zero_lt_one⟩) := by
      dsimp [av, A']
      rfl
    refine congrArg (fun t : ℝ* => t - ω) hAcast ▸ ?_
    apply InfiniteNegSub.of.InfinitePos _ InfinitePosInfty


-- created on 2023-06-18
-- updated on 2026-12-23
