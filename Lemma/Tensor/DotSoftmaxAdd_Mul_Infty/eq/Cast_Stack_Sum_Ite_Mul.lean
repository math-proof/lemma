import Lemma.Tensor.SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block
import Lemma.Tensor.XEqGetS.of.XEq.GtLength
import Lemma.Tensor.XEqDotS.of.XEq
import Lemma.Tensor.MapDot.eq.DotMapS.of.All_Eq_Add.All_Eq_Mul
import Lemma.Tensor.Dot.eq.Stack_Sum_MulGetS
open Tensor
set_option maxHeartbeats 500000

private lemma sum_sc {m : ℕ} (h : Fin m → ℝ) : ((∑ k, h k : ℝ) : Tensor ℝ []) = ∑ k, ((h k : ℝ) : Tensor ℝ []) := by
  let φ : ℝ →+ Tensor ℝ [] := AddMonoidHom.mk' (fun x => (x : Tensor ℝ [])) (fun x y => by apply Eq.of.EqDataS; rfl)
  exact map_sum φ h Finset.univ

private lemma ndarray_sum_sc
  {m : ℕ}
-- given
  (h : Fin m → ℝ) :
-- imply
  ((∑ k : Fin m, h[k] : ℝ) : NDArray ℝ []) = ∑ k : Fin m, ((h[k] : ℝ) : NDArray ℝ []) := by
-- proof
  let φ : ℝ →+ NDArray ℝ [] := AddMonoidHom.mk' (fun x => (x : NDArray ℝ [])) (fun x y => by apply congrArg NDArray.mk; rfl)
  exact map_sum φ h Finset.univ

private lemma real_row
  {m d : ℕ}
  (b : Fin m → ℝ)
  (v : Fin m → Fin d → ℝ) :
  (([j < m] ((b j : ℝ) : Tensor ℝ [])) : Tensor ℝ [m]) ⬝ᵥ (([j < m] [l < d] ((v j l : ℝ) : Tensor ℝ [])) : Tensor ℝ [m, d]) =
    [l < d] (((∑ j, b j * v j l : ℝ)) : Tensor ℝ []) := by
  rw [Dot.eq.Stack_Sum_MulGetS.vm]
  congr 1
  funext l
  rw [sum_sc]
  congr 1
  funext k
  have h1 : ([j < m] ((b j : ℝ) : Tensor ℝ []))[k] = ((b k : ℝ) : Tensor ℝ []) := EqGetStack.fin (fun j => ((b j : ℝ) : Tensor ℝ [])) k
  have h2 : (([j < m] [l < d] ((v j l : ℝ) : Tensor ℝ [])) : Tensor ℝ [m, d])[k][l] = ((v k l : ℝ) : Tensor ℝ []) := by
    have := EqGetStack.fin (fun j => ([l < d] ((v j l : ℝ) : Tensor ℝ []) : Tensor ℝ [d])) k
    simp only [GetElem.getElem] at this ⊢
    erw [this]
    exact EqGetStack.fin (fun l => ((v k l : ℝ) : Tensor ℝ [])) l
  simp only [id]
  rw [h1, h2]
  apply Eq.of.EqDataS
  rfl

private lemma ndarray_real_row
  {m d : ℕ}
-- given
  (b : Fin m → ℝ)
  (v : Fin m → Fin d → ℝ) :
-- imply
  ([j : m] ((b[j] : ℝ) : NDArray ℝ []) : NDArray ℝ [m]) ⬝ᵥ ([j : m] [l : d] ((v j l : ℝ) : NDArray ℝ []) : NDArray ℝ [m, d]) =
    [l : d] ((∑ j : Fin m, b[j] * v j l : ℝ) : NDArray ℝ []) := by
-- proof
  rw [Dot.eq.Stack_Sum_MulGetS.ndarray_vm]
  congr 1
  funext l
  erw [ndarray_sum_sc (fun j => b[j] * v j l)]
  congr 1
  funext k
  have h1 : ([j : m] ((b[j] : ℝ) : NDArray ℝ []))[k] = ((b[k] : ℝ) : NDArray ℝ []) := EqGetStack.ndarray (fun j => ((b[j] : ℝ) : NDArray ℝ [])) k
  have h2 : ([j : m] [l : d] ((v j l : ℝ) : NDArray ℝ []) : NDArray ℝ [m, d])[k][l] = ((v k l : ℝ) : NDArray ℝ []) := by
    have := EqGetStack.ndarray (fun j => ([l : d] ((v j l : ℝ) : NDArray ℝ []) : NDArray ℝ [d])) k
    simp only [GetElem.getElem] at this ⊢
    erw [this]
    exact EqGetStack.ndarray (fun l => ((v k l : ℝ) : NDArray ℝ [])) l
  simp only [id]
  rw [h1, h2]
  apply congrArg NDArray.mk
  rfl

/--
Row of a hyperreal masked softmax times a matrix of values.
For logits \( a_{ij} \), a mask \( P \) leaving every row at least one unmasked entry, weights \( w_{ij} \) with
\( w_{ij} = e^{a_{ij}} / \sum_{k : P_{ik}} e^{a_{ik}} \) on the unmasked entries, and values \( v_{ij\ell} \) (which may depend on the row \( i \)):
\[
\operatorname{softmax}(a + ([P] - 1)\infty)_i \, V_i \approx \Bigl[ \sum_j [P_{ij}]\, w_{ij}\, v_{ij\ell} \Bigr]_\ell .
\]
-/
@[path]
private lemma row
  {n m d : ℕ}
-- given
  (P : Fin n → Fin m → Prop)
  [∀ i j, Decidable (P i j)]
  (a w : Fin n → Fin m → ℝ)
  (v : Fin n → Fin m → Fin d → ℝ)
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → w i j = Real.exp (a i j) / ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k))
  (i : Fin n) :
-- imply
  let Ξ : Tensor ℝ* [n, m] := [i < n] [j < m] (Bool.toNat (decide (P i j)))
  let A : Tensor ℝ* [n, m] := ([i < n] [j < m] (a i j : Tensor ℝ []) : Tensor ℝ [n, m])
  let Vᵢ : Tensor ℝ [m, d] := [j < m] [l < d] (v i j l : Tensor ℝ [])
  ((A + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : Tensor ℝ* [m, d]) ≈
    ((([l < d] ((∑ j, (if P i j then w i j else 0) * v i j l : ℝ) : Tensor ℝ [])) : Tensor ℝ [d]) : Tensor ℝ* [d]) := by
-- proof
  intro Ξ A Vᵢ
  have h0 := SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block (P := P) (a := a) (w := w) h_ne h
  have h1 := XEqGetS.of.XEq.GtLength.fin (i := i) (by change (i : ℕ) < n; exact i.isLt) h0
  let X : Tensor ℝ [n, m] := [i < n] [j < m] (((if P i j then w i j else 0 : ℝ) : Tensor ℝ []))
  let B : Tensor ℝ [m] := [j < m] (((if P i j then w i j else 0 : ℝ)) : Tensor ℝ [])
  have h2 : ((X : Tensor ℝ* [n, m])).get i = (B : Tensor ℝ* [m]) := by
    have e1 : ((X : Tensor ℝ* [n, m])).get i = ((id (α := Tensor ℝ [m]) (X.get i) : Tensor ℝ [m]) : Tensor ℝ* [m]) :=
      GetMap.eq.MapGet.fin (X := X) Hyperreal.ofReal i
    rw [e1]
    congr 1
    exact EqGetStack.fin (fun i : Fin n => ([j < m] (((if P i j then w i j else 0 : ℝ) : Tensor ℝ [])) : Tensor ℝ [m])) i
  have h1 := h1.trans (Tensor.XEq.of.Eq h2)
  have h3 := XEqDotS.of.XEq (X := Vᵢ) h1
  have h4 : (B : Tensor ℝ* [m]) ⬝ᵥ (Vᵢ : Tensor ℝ* [m, d]) = ((id (α := Tensor ℝ [d]) (B ⬝ᵥ Vᵢ) : Tensor ℝ [d]) : Tensor ℝ* [d]) := by
    have := MapDot.eq.DotMapS.of.All_Eq_Add.All_Eq_Mul (f := Hyperreal.ofReal) (fun a b => Hyperreal.coe_mul a b) (fun a b => Hyperreal.coe_add a b) B Vᵢ
    exact this.symm
  rw [real_row] at h4
  exact h3.trans (Tensor.XEq.of.Eq h4)

@[path]
private lemma ndarray_row
  {n m d : ℕ}
  {P : Fin n → Fin m → Prop} [∀ i j, Decidable (P i j)]
  {a w : Fin n → Fin m → ℝ}
-- given
  (v : Fin n → Fin m → Fin d → ℝ)
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → w i j = Real.exp (a i j) / ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k))
  (i : Fin n) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] ((decide (P i j) : Bool).toNat)
  let A : NDArray ℝ* [n, m] := ([i : n] [j : m] (a i j : NDArray ℝ []) : NDArray ℝ [n, m])
  let Vᵢ : NDArray ℝ [m, d] := [j : m] [l : d] (v i j l : NDArray ℝ [])
  ((A + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (Vᵢ : NDArray ℝ* [m, d]) ≈
    (([l : d] ((∑ j, (if P i j then w i j else 0) * v i j l : ℝ) : NDArray ℝ []) : NDArray ℝ [d]) : NDArray ℝ* [d]) := by
-- proof
  intro Ξ A Vᵢ
  have h0 := SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block.ndarray (P := P) (a := a) (w := w) h_ne h
  have h1 := XEqGetS.of.XEq.GtLength.ndarray (i := i) (by change (i : ℕ) < n; exact i.isLt) h0
  let X : NDArray ℝ [n, m] := [i : n] [j : m] ((if P i j then w i j else 0 : ℝ) : NDArray ℝ [])
  let B : NDArray ℝ [m] := [j : m] ((if P i j then w i j else 0 : ℝ) : NDArray ℝ [])
  have h2 : (X : NDArray ℝ* [n, m]).get i = (B : NDArray ℝ* [m]) := by
    have e1 : (X : NDArray ℝ* [n, m]).get i = ((id (α := NDArray ℝ [m]) (X.get i) : NDArray ℝ [m]) : NDArray ℝ* [m]) :=
      GetMap.eq.MapGet.ndarray (X := X) Hyperreal.ofReal i
    rw [e1]
    congr 1
    exact EqGetStack.ndarray (fun i : Fin n => ([j : m] ((if P i j then w i j else 0 : ℝ) : NDArray ℝ []) : NDArray ℝ [m])) i
  have h1 := h1.trans (XEq.of.Eq.ndarray h2)
  have h3 := XEqDotS.of.XEq.ndarray (X := Vᵢ) h1
  have h4 : (B : NDArray ℝ* [m]) ⬝ᵥ (Vᵢ : NDArray ℝ* [m, d]) = ((id (α := NDArray ℝ [d]) (B ⬝ᵥ Vᵢ) : NDArray ℝ [d]) : NDArray ℝ* [d]) := by
    have := MapDot.eq.DotMapS.of.All_Eq_Add.All_Eq_Mul.ndarray (f := Hyperreal.ofReal) (fun a b => Hyperreal.coe_mul a b) (fun a b => Hyperreal.coe_add a b) B Vᵢ
    exact this.symm
  apply h3.trans
  apply XEq.of.Eq.ndarray
  refine h4.trans ?_
  exact congrArg (fun z : NDArray ℝ [d] => (z : NDArray ℝ* [d])) (ndarray_real_row (fun j => if P i j then w i j else 0) (fun j l => v i j l))

/--
Matrix form of  when the values \( v_{j\ell} \) do not depend on the row:
\[
\operatorname{softmax}(a + ([P] - 1)\infty)\, V \approx \Bigl[ \sum_j [P_{ij}]\, w_{ij}\, v_{j\ell} \Bigr]_{i\ell} .
\]
-/
@[path]
private lemma main
  {n m d : ℕ}
-- given
  (P : Fin n → Fin m → Prop)
  [∀ i j, Decidable (P i j)]
  (a w : Fin n → Fin m → ℝ)
  (v : Fin m → Fin d → ℝ)
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → w i j = Real.exp (a i j) / ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k)) :
-- imply
  let Ξ : Tensor ℝ* [n, m] := [i < n] [j < m] (Bool.toNat (decide (P i j)))
  let A : Tensor ℝ* [n, m] := ([i < n] [j < m] (a i j : Tensor ℝ []) : Tensor ℝ [n, m])
  let V : Tensor ℝ [m, d] := [j < m] [l < d] (v j l : Tensor ℝ [])
  (A + (Ξ - 1) * ∞).softmax ⬝ᵥ (V : Tensor ℝ* [m, d]) ≈
    ((([i < n] [l < d] ((∑ j, (if P i j then w i j else 0) * v j l : ℝ) : Tensor ℝ [])) : Tensor ℝ [n, d]) : Tensor ℝ* [n, d]) := by
-- proof
  intro Ξ A V
  apply XEq.of.All_XEqGetS.GtLength_0 (h := by simp [List.matmul_shape])
  intro i'
  have hi : (i' : ℕ) < n := i'.isLt
  let i : Fin n := ⟨i', hi⟩
  have h0 := row P a w (fun i => v) h_ne h i
  have e1 : ((A + (Ξ - 1) * ∞).softmax ⬝ᵥ (V : Tensor ℝ* [m, d])).get i' = ((A + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (V : Tensor ℝ* [m, d]) :=
    GetDot.eq.DotGet.fin _ _ i
  let Y : Tensor ℝ [n, d] := [i < n] [l < d] ((∑ j, (if P i j then w i j else 0) * v j l : ℝ) : Tensor ℝ [])
  have e2 : ((Y : Tensor ℝ* [n, d])).get i' = ((id (α := Tensor ℝ [d]) (Y.get i) : Tensor ℝ [d]) : Tensor ℝ* [d]) :=
    GetMap.eq.MapGet.fin (X := Y) Hyperreal.ofReal i
  have e3 : Y.get i = ([l < d] ((∑ j, (if P i j then w i j else 0) * v j l : ℝ) : Tensor ℝ []) : Tensor ℝ [d]) :=
    EqGetStack.fin (fun i : Fin n => ([l < d] ((∑ j, (if P i j then w i j else 0) * v j l : ℝ) : Tensor ℝ []) : Tensor ℝ [d])) i
  have e4 : ((Y : Tensor ℝ* [n, d])).get i' = ((([l < d] ((∑ j, (if P i j then w i j else 0) * v j l : ℝ) : Tensor ℝ [])) : Tensor ℝ [d]) : Tensor ℝ* [d]) := by
    rw [e2]
    simp only [id]
    rw [e3]
  exact (Tensor.XEq.of.Eq e1).trans (h0.trans (Tensor.XEq.of.Eq e4.symm))

@[path]
private lemma ndarray
  {n m d : ℕ}
  {P : Fin n → Fin m → Prop} [∀ i j, Decidable (P i j)]
  {a w : Fin n → Fin m → ℝ}
-- given
  (v : Fin m → Fin d → ℝ)
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → w i j = Real.exp (a i j) / ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k)) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] ((decide (P i j) : Bool).toNat)
  let A : NDArray ℝ* [n, m] := ([i : n] [j : m] (a i j : NDArray ℝ []) : NDArray ℝ [n, m])
  let V : NDArray ℝ [m, d] := [j : m] [l : d] (v j l : NDArray ℝ [])
  (A + (Ξ - 1) * ∞).softmax ⬝ᵥ (V : NDArray ℝ* [m, d]) ≈
    (([i : n] [l : d] ((∑ j, (if P i j then w i j else 0) * v j l : ℝ) : NDArray ℝ []) : NDArray ℝ [n, d]) : NDArray ℝ* [n, d]) := by
-- proof
  intro Ξ A V
  apply XEq.of.All_XEqGetS.GtLength_0.ndarray (h := by simp [List.matmul_shape])
  intro i'
  have hi : (i' : ℕ) < n := i'.isLt
  let i : Fin n := ⟨i', hi⟩
  have h0 := ndarray_row (P := P) (a := a) (w := w) (fun i => v) h_ne h i
  have e1 : ((A + (Ξ - 1) * ∞).softmax ⬝ᵥ (V : NDArray ℝ* [m, d])).get i' = ((A + (Ξ - 1) * ∞).softmax.get i) ⬝ᵥ (V : NDArray ℝ* [m, d]) :=
    GetDot.eq.DotGet.ndarray _ _ i
  let Y : NDArray ℝ [n, d] := [i : n] [l : d] ((∑ j, (if P i j then w i j else 0) * v j l : ℝ) : NDArray ℝ [])
  have e2 : (Y : NDArray ℝ* [n, d]).get i' = ((id (α := NDArray ℝ [d]) (Y.get i) : NDArray ℝ [d]) : NDArray ℝ* [d]) :=
    GetMap.eq.MapGet.ndarray (X := Y) Hyperreal.ofReal i
  have e3 : Y.get i = ([l : d] ((∑ j, (if P i j then w i j else 0) * v j l : ℝ) : NDArray ℝ []) : NDArray ℝ [d]) :=
    EqGetStack.ndarray (fun i : Fin n => ([l : d] ((∑ j, (if P i j then w i j else 0) * v j l : ℝ) : NDArray ℝ []) : NDArray ℝ [d])) i
  refine (XEq.of.Eq.ndarray e1).trans (h0.trans (XEq.of.Eq.ndarray ?_))
  erw [e2]
  simp only [id]
  rw [e3]


-- created on 2026-10-01
-- updated on 2026-12-31
