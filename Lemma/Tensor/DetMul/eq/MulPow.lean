import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataMul.eq.Mul_Data
import Lemma.Tensor.DetMul.eq.MulProd
import Lemma.Tensor.GetMul.eq.MulGet
import Lemma.Tensor.Pow.eq.TensorListPow
import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Vector.GetMul.eq.Mul_Get
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor Vector


@[path]
private lemma main
  [CommRing α]
-- given
  (a : α)
  (X : Tensor α [n, n]) :
-- imply
  (a * X).det = a ^ n * X.det := by
-- proof
  let a0 : Tensor α [] := a
  let f (_ : Fin n) : Tensor α [] := a0
  let v : Tensor α [n] := [i < n] f i
  have hAX : a * X = X * a := by
    apply Eq.of.EqDataS
    rw [DataMul.eq.Mul_Data, DataMul.eq.MulData]
    apply Vector.Eq.of.All_EqGetS.fin
    intro t
    rw [Vector.GetMul.eq.Mul_Get.fin, Vector.GetMul.eq.MulGet.fin]
    exact mul_comm a _
  have hrow (i : Fin n) : v * id (α := Tensor α [n]) X[i] = id (α := Tensor α [n]) X[i] * a := by
    apply Tensor.Eq.of.All_EqGetS.fin
    intro j
    have hL : ((v * id (α := Tensor α [n]) X[i])[j] : Tensor α []) =
        (v[j] : Tensor α []) * ((id (α := Tensor α [n]) X[i])[j] : Tensor α []) :=
      GetMul.eq.MulGetS v (id (α := Tensor α [n]) X[i]) j
    have hR : ((id (α := Tensor α [n]) X[i] * a)[j] : Tensor α []) =
        ((id (α := Tensor α [n]) X[i])[j] : Tensor α []) * (a : α) :=
      GetMul.eq.MulGet.scalar (id (α := Tensor α [n]) X[i]) a j
    apply hL.trans
    have hvj : (v[j] : Tensor α []) = a0 :=
      EqGetStack.fin f j
    rw [hvj]
    refine Eq.trans ?_ hR.symm
    let tij : Tensor α [] := (id (α := Tensor α [n]) X[i])[j]
    have hsa : (id (α := Tensor α [n]) X[i])[j] * a = ⟨tij.data * a⟩ := by
      simp [tij, HMul.hMul]
      rfl
    rw [hsa]
    apply Eq.of.EqDataS
    simp [HMul.hMul, Mul.mul]
    apply Subtype.ext
    have ha0 : a0.data.val = [a] := rfl
    have hlen : (id (α := Tensor α [n]) X[i])[j].data.val.length = 1 :=
      (show [n].tail.prod = 1 from rfl) ▸ (id (α := Tensor α [n]) X[i])[j].data.property
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    change List.zipWith Mul.mul a0.data.val (id (α := Tensor α [n]) X[i])[j].data.val =
      List.map (fun y => Mul.mul y a) tij.data.val
    rw [ha0, hx]
    simp [List.zipWith, List.map]
    exact mul_comm a x
  have hstack : ([_ < n] v) * X = X * a := by
    erw [MulStack.eq.Stack_Mul.fin X (fun _ : Fin n => v)]
    apply Tensor.Eq.of.All_EqGetS.fin
    intro i
    have hL : ([i < n] (v * id (α := Tensor α [n]) X[i]))[i] =
        v * id (α := Tensor α [n]) X[i] :=
      EqGetStack.fin (fun i : Fin n => v * id (α := Tensor α [n]) X[i]) i
    have hR : (X * a)[i] = X[i] * a :=
      GetMul.eq.MulGet.scalar X a i
    apply hL.trans
    apply (hrow i).trans
    exact hR.symm
  have hprod : (v.prod : Tensor α []) = (a : Tensor α []) ^ n := by
    apply Eq.trans (Prod_0.eq.Prod_Get v)
    apply Eq.trans
    ·
      apply Finset.prod_congr rfl
      intro i _
      exact EqGetStack.fin f i
    ·
      have hf : f = fun _ : Fin n => a0 := rfl
      rw [hf]
      apply Eq.trans (Finset.prod_const (s := Finset.univ) (b := a0))
      apply congrArg (fun k : ℕ => a0 ^ k)
      simp [Finset.card_univ, Fintype.card_fin]
  rw [hAX, ← hstack, DetMul.eq.MulProd v X, hprod]
  apply Eq.of.EqDataS
  apply Subtype.ext
  have hr : (a ^ n * X.det).data.val = (a ^ n * X.det.data).val :=
    congrArg (fun v => v.val) (DataMul.eq.Mul_Data (a ^ n) X.det)
  rw [hr]
  simp [HMul.hMul]
  cases hA : (a0 ^ n).data with
  | mk xs hxs =>
    cases hB : X.det.data with
    | mk ys hys =>
      simp
      have hxs' : xs = [a ^ n] := by
        have := congrArg (fun t : Tensor α [] => t.data.val) (Pow.eq.TensorListPow a n)
        rwa [hA] at this
      have hlen : ys.length = 1 := by
        have := X.det.data.property
        rw [hB] at this
        exact (show ([n, n].take ([n, n].length - 2)).prod = 1 from rfl) ▸ this
      obtain ⟨x, hys'⟩ := List.length_eq_one_iff.mp hlen
      erw [hA, hB]
      subst hxs'
      subst hys'
      simp [List.Vector.map]
      rfl

@[path]
private lemma ndarray
  [CommRing α]
-- given
  (a : α)
  (X : NDArray α [n, n]) :
-- imply
  (a * X).det = a ^ n * X.det := by
-- proof
  let a0 : NDArray α [] := a
  let f (_ : Fin n) : NDArray α [] := a0
  let v : NDArray α [n] := [i : n] f i
  have hAX : a * X = X * a := by
    apply ndarray_data_injective
    funext t
    rw [DataMul.eq.Mul_Data.ndarray, DataMul.eq.MulData.ndarray]
    exact mul_comm a (X.data t)
  have hrow (i : Fin n) : v * id (α := NDArray α [n]) X[i] = id (α := NDArray α [n]) X[i] * a := by
    apply Eq.of.All_EqGetS.ndarray
    intro j
    have hL : (v * id (α := NDArray α [n]) X[i])[j] =
        v[j] * (id (α := NDArray α [n]) X[i])[j] :=
      GetMul.eq.MulGetS.ndarray v (id (α := NDArray α [n]) X[i]) j
    have hR : (id (α := NDArray α [n]) X[i] * a)[j] =
        (id (α := NDArray α [n]) X[i])[j] * a :=
      GetMul.eq.MulGet.ndarray_scalar (id (α := NDArray α [n]) X[i]) a j
    apply hL.trans
    have hvj : v[j] = a0 :=
      EqGetStack.ndarray f j
    rw [hvj]
    refine Eq.trans ?_ hR.symm
    apply ndarray_data_injective
    funext k
    fin_cases k
    simp [a0, HMul.hMul, Mul.mul]
    exact mul_comm a _
  have hstack : NDArray.Stack n (fun _ => v) * X = X * a := by
    erw [MulStack.eq.Stack_Mul.ndarray_fin X (fun _ : Fin n => v)]
    apply Eq.of.All_EqGetS.ndarray
    intro i
    have hL : ([i : n] (v * id (α := NDArray α [n]) X[i]))[i] =
        v * id (α := NDArray α [n]) X[i] :=
      EqGetStack.ndarray (fun i : Fin n => v * id (α := NDArray α [n]) X[i]) i
    have hR : (X * a)[i] = X[i] * a :=
      GetMul.eq.MulGet.ndarray_scalar X a i
    apply hL.trans
    apply (hrow i).trans
    exact hR.symm
  have hprod : (v.prod : NDArray α []) = (a : NDArray α []) ^ n := by
    apply Eq.trans (Prod_0.eq.Prod_Get.ndarray v)
    apply Eq.trans
    ·
      apply Finset.prod_congr rfl
      intro i _
      exact EqGetStack.ndarray f i
    ·
      have hf : f = fun _ : Fin n => a0 := rfl
      rw [hf]
      apply Eq.trans (Finset.prod_const (s := Finset.univ) (b := a0))
      apply congrArg (fun k : ℕ => a0 ^ k)
      simp [Finset.card_univ, Fintype.card_fin]
  rw [hAX, ← hstack, DetMul.eq.MulProd.ndarray v X, hprod]
  apply ndarray_data_injective
  funext k
  fin_cases k
  rw [Pow.eq.TensorListPow.ndarray]
  simp [HMul.hMul]
  rfl


-- created on 2020-08-19
-- updated on 2026-12-23
