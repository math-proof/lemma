import Lemma.Tensor.SoftmaxAdd_Mul_Infty.eq.Stack_Div_Sum
import Lemma.Tensor.MapStack.eq.Stack_Map
import Lemma.Tensor.XEq.of.Eq
import Lemma.Tensor.MapExp.eq.ExpMap.of.All_EqUFnExp_ExpUFn
import Lemma.Tensor.MapMul.eq.MulMapS.of.All_Eq_Mul
import Lemma.Tensor.MapDiv.eq.DivMapS.of.All_Eq_Div
import Lemma.Tensor.SumMap.eq.MapSum.of.All_EqUFnAdd
open Tensor Hyperreal
set_option maxHeartbeats 500000


private lemma coe_scalar
-- given
  (b : Bool) :
-- imply
  ((b.toNat : ℕ) : Tensor ℝ* []) = ((b.toNat : ℕ) : Tensor ℝ []).map Hyperreal.ofReal := by
-- proof
  apply Eq.of.EqDataS
  cases b <;> rfl

private lemma ndarray_coe_scalar
-- given
  (b : Bool) :
-- imply
  ((b.toNat : ℕ) : NDArray ℝ* []) = ((b.toNat : ℕ) : NDArray ℝ []).map Hyperreal.ofReal := by
-- proof
  cases b <;> rfl

private lemma coe_mask
  {n m : ℕ}
-- given
  (p : Fin n → Fin m → Bool) :
-- imply
  ([i < n] [j < m] (Bool.toNat (p i j)) : Tensor ℝ* [n, m]) = (([i < n] [j < m] (Bool.toNat (p i j)) : Tensor ℝ [n, m]) : Tensor ℝ* [n, m]) := by
-- proof
  have h1 : (([i < n] [j < m] (Bool.toNat (p i j)) : Tensor ℝ [n, m]).map Hyperreal.ofReal) =
      [i < n] (([j < m] (Bool.toNat (p i j)) : Tensor ℝ [m]).map Hyperreal.ofReal) :=
    MapStack.eq.Stack_Map (f := Hyperreal.ofReal)
      (fun i : Fin n => [j < m] (Bool.toNat (p i j) : Tensor ℝ []))
  rw [h1]
  congr 1
  funext i
  have h2 : (([j < m] (Bool.toNat (p i j)) : Tensor ℝ [m]).map Hyperreal.ofReal) =
      [j < m] ((Bool.toNat (p i j) : Tensor ℝ []).map Hyperreal.ofReal) :=
    MapStack.eq.Stack_Map (f := Hyperreal.ofReal)
      (fun j : Fin m => (Bool.toNat (p i j) : Tensor ℝ []))
  rw [h2]
  simp only [← coe_scalar]

private lemma ndarray_coe_mask
  {n m : ℕ}
-- given
  (p : Fin n → Fin m → Bool) :
-- imply
  ([i : n] [j : m] (Bool.toNat (p i j)) : NDArray ℝ* [n, m]) =
    (([i : n] [j : m] (Bool.toNat (p i j)) : NDArray ℝ [n, m]) : NDArray ℝ* [n, m]) := by
-- proof
  change ([i : n] [j : m] (Bool.toNat (p i j) : NDArray ℝ* [])) =
    [i : n] [j : m] ((Bool.toNat (p i j) : NDArray ℝ []).map Hyperreal.ofReal)
  simp only [← ndarray_coe_scalar]

private lemma row_cast
  {m : ℕ}
-- given
  (X Y : Tensor ℝ [m]) :
-- imply
  Exp.exp (X : Tensor ℝ* [m]) * (Y : Tensor ℝ* [m]) / id (α := Tensor ℝ* []) ((Exp.exp (X : Tensor ℝ* [m]) * (Y : Tensor ℝ* [m])).sum 0) =
    ((Exp.exp X * Y / id (α := Tensor ℝ []) ((Exp.exp X * Y).sum 0) : Tensor ℝ [m]) : Tensor ℝ* [m]) := by
-- proof
  have hmul : ∀ a b : ℝ, Hyperreal.ofReal (a * b) = Hyperreal.ofReal a * Hyperreal.ofReal b := fun a b => Hyperreal.coe_mul a b
  have hdiv : ∀ a b : ℝ, Hyperreal.ofReal (a / b) = Hyperreal.ofReal a / Hyperreal.ofReal b := fun a b => Hyperreal.coe_div a b
  have hadd : ∀ a b : ℝ, Hyperreal.ofReal (a + b) = Hyperreal.ofReal a + Hyperreal.ofReal b := fun a b => Hyperreal.coe_add a b
  have hexp := MapExp.eq.ExpMap.of.All_EqUFnExp_ExpUFn (f := Hyperreal.ofReal) (fun x => OfRealExp.eq.ExpOfReal x) X
  change _ = (Exp.exp X * Y / id (α := Tensor ℝ []) ((Exp.exp X * Y).sum 0)).map Hyperreal.ofReal
  rw [MapDiv.eq.DivMapS.of.All_Eq_Div.scalar hdiv]
  rw [MapMul.eq.MulMapS.of.All_Eq_Mul hmul]
  have hs : ((Exp.exp X * Y).sum 0).map Hyperreal.ofReal = (((Exp.exp X * Y).map Hyperreal.ofReal).sum 0) := (MapSum.eq.SumMap.of.All_EqUFnAdd hadd _ 0)
  simp only [id]
  erw [hs]
  erw [MapMul.eq.MulMapS.of.All_Eq_Mul hmul (Exp.exp X) Y, hexp]

private lemma ndarray_row_cast
  {m : ℕ}
-- given
  (X Y : NDArray ℝ [m]) :
-- imply
  Exp.exp (X : NDArray ℝ* [m]) * (Y : NDArray ℝ* [m]) / id (α := NDArray ℝ* []) ((Exp.exp (X : NDArray ℝ* [m]) * (Y : NDArray ℝ* [m])).sum 0) =
    ((Exp.exp X * Y / id (α := NDArray ℝ []) ((Exp.exp X * Y).sum 0) : NDArray ℝ [m]) : NDArray ℝ* [m]) := by
-- proof
  have hmul : ∀ a b : ℝ, Hyperreal.ofReal (a * b) = Hyperreal.ofReal a * Hyperreal.ofReal b := fun a b => Hyperreal.coe_mul a b
  have hdiv : ∀ a b : ℝ, Hyperreal.ofReal (a / b) = Hyperreal.ofReal a / Hyperreal.ofReal b := fun a b => Hyperreal.coe_div a b
  have hadd : ∀ a b : ℝ, Hyperreal.ofReal (a + b) = Hyperreal.ofReal a + Hyperreal.ofReal b := fun a b => Hyperreal.coe_add a b
  have hexp := MapExp.eq.ExpMap.of.All_EqUFnExp_ExpUFn.ndarray (f := Hyperreal.ofReal) (fun x => OfRealExp.eq.ExpOfReal x) X
  change _ = (Exp.exp X * Y / id (α := NDArray ℝ []) ((Exp.exp X * Y).sum 0)).map Hyperreal.ofReal
  rw [MapDiv.eq.DivMapS.of.All_Eq_Div.ndarray_scalar hdiv]
  rw [MapMul.eq.MulMapS.of.All_Eq_Mul.ndarray hmul]
  have hs : ((Exp.exp X * Y).sum 0).map Hyperreal.ofReal = (((Exp.exp X * Y).map Hyperreal.ofReal).sum 0) :=
    MapSum.eq.SumMap.of.All_EqUFnAdd.ndarray hadd _ 0
  simp only [id]
  erw [hs]
  erw [MapMul.eq.MulMapS.of.All_Eq_Mul.ndarray hmul (Exp.exp X) Y, hexp]

/--
The hyperreal masked softmax of a real tensor is (infinitely close to) a *real* tensor:
the row-wise formula \( \frac{e^{A_i} \odot \Xi_i}{\sum_j e^{A_{ij}} \Xi_{ij}} \) computed over \(\mathbb{R}\) and then cast to \(\mathbb{R}^*\),
where \( \Xi_{ij} = [p(i, j)] \) and every row has an unmasked entry.
-/
@[path]
private lemma main
  {n m : ℕ}
  {p : Fin n → Fin m → Bool}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, p i j = true)
  (A : Tensor ℝ [n, m]) :
-- imply
  let Ξ : Tensor ℝ* [n, m] := [i < n] [j < m] (Bool.toNat (p i j))
  let A' : Tensor ℝ* [n, m] := A
  let Ξ₀ : Tensor ℝ [n, m] := [i < n] [j < m] (Bool.toNat (p i j))
  (A' + (Ξ - 1) * ∞).softmax ≈
    (([i < n] (Exp.exp A[i] * Ξ₀[i] / id (α := Tensor ℝ []) ((Exp.exp A[i] * Ξ₀[i]).sum 0)) : Tensor ℝ [n, m]) : Tensor ℝ* [n, m]) := by
-- proof
  intro Ξ A' Ξ₀
  have hmain : (A' + (Ξ - 1) * ∞).softmax ≈ [i < n] (Exp.exp A'[i] * Ξ[i] / id (α := Tensor ℝ* []) ((Exp.exp A'[i] * Ξ[i]).sum 0)) :=
    SoftmaxAdd_Mul_Infty.eq.Stack_Div_Sum h_ne A
  have hΞ : Ξ = (Ξ₀ : Tensor ℝ* [n, m]) := coe_mask _
  have hrow : ∀ i : Fin n, Exp.exp A'[i] * Ξ[i] / id (α := Tensor ℝ* []) ((Exp.exp A'[i] * Ξ[i]).sum 0) =
      ((id (α := Tensor ℝ [m]) (Exp.exp A[i] * Ξ₀[i] / id (α := Tensor ℝ []) ((Exp.exp A[i] * Ξ₀[i]).sum 0)) : Tensor ℝ [m]) : Tensor ℝ* [m]) := by
    intro i
    have h1 : A'[i] = ((id (α := Tensor ℝ [m]) A[i] : Tensor ℝ [m]) : Tensor ℝ* [m]) :=
      GetMap.eq.MapGet.fin (X := A) Hyperreal.ofReal ⟨i, by simp [Tensor.length]⟩
    have h2 : Ξ[i] = ((id (α := Tensor ℝ [m]) Ξ₀[i] : Tensor ℝ [m]) : Tensor ℝ* [m]) := by
      rw [hΞ]
      exact GetMap.eq.MapGet.fin (X := Ξ₀) Hyperreal.ofReal ⟨i, by simp [Tensor.length]⟩
    rw [h1, h2]
    apply row_cast (id (α := Tensor ℝ [m]) A[i]) (id (α := Tensor ℝ [m]) Ξ₀[i])
  apply hmain.trans
  apply Tensor.XEq.of.Eq
  refine (congrArg (fun f => ([i < n] f i : Tensor ℝ* [n, m])) (funext hrow)).trans ?_
  symm
  apply MapStack.eq.Stack_Map (f := Hyperreal.ofReal) (fun i : Fin n => (id (α := Tensor ℝ [m]) (Exp.exp A[i] * Ξ₀[i] / id (α := Tensor ℝ []) ((Exp.exp A[i] * Ξ₀[i]).sum 0))))

@[path]
private lemma ndarray
  {n m : ℕ}
  {p : Fin n → Fin m → Bool}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, p i j = true)
  (A : NDArray ℝ [n, m]) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] (Bool.toNat (p i j))
  let A' : NDArray ℝ* [n, m] := A
  let Ξ₀ : NDArray ℝ [n, m] := [i : n] [j : m] (Bool.toNat (p i j))
  (A' + (Ξ - 1) * ∞).softmax ≈
    (([i : n] (Exp.exp A[i] * Ξ₀[i] / id (α := NDArray ℝ []) ((Exp.exp A[i] * Ξ₀[i]).sum 0)) : NDArray ℝ [n, m]) : NDArray ℝ* [n, m]) := by
-- proof
  intro Ξ A' Ξ₀
  have hmain : (A' + (Ξ - 1) * ∞).softmax ≈ [i : n] (Exp.exp A'[i] * Ξ[i] / id (α := NDArray ℝ* []) ((Exp.exp A'[i] * Ξ[i]).sum 0)) :=
    SoftmaxAdd_Mul_Infty.eq.Stack_Div_Sum.ndarray h_ne A
  have hΞ : Ξ = (Ξ₀ : NDArray ℝ* [n, m]) := ndarray_coe_mask _
  have hrow : ∀ i : Fin n, Exp.exp A'[i] * Ξ[i] / id (α := NDArray ℝ* []) ((Exp.exp A'[i] * Ξ[i]).sum 0) =
      ((id (α := NDArray ℝ [m]) (Exp.exp A[i] * Ξ₀[i] / id (α := NDArray ℝ []) ((Exp.exp A[i] * Ξ₀[i]).sum 0)) : NDArray ℝ [m]) : NDArray ℝ* [m]) := by
    intro i
    have h1 : A'[i] = ((id (α := NDArray ℝ [m]) A[i] : NDArray ℝ [m]) : NDArray ℝ* [m]) :=
      GetMap.eq.MapGet.ndarray (X := A) Hyperreal.ofReal ⟨i.val, i.isLt⟩
    have h2 : Ξ[i] = ((id (α := NDArray ℝ [m]) Ξ₀[i] : NDArray ℝ [m]) : NDArray ℝ* [m]) := by
      rw [hΞ]
      exact GetMap.eq.MapGet.ndarray (X := Ξ₀) Hyperreal.ofReal ⟨i.val, i.isLt⟩
    rw [h1, h2]
    exact ndarray_row_cast (id (α := NDArray ℝ [m]) A[i]) (id (α := NDArray ℝ [m]) Ξ₀[i])
  apply hmain.trans
  apply XEq.of.Eq.ndarray
  refine (congrArg (fun f => ([i : n] f i : NDArray ℝ* [n, m])) (funext hrow)).trans ?_
  symm
  exact MapStack.eq.Stack_Map.ndarray (f := Hyperreal.ofReal)
    (fun i : Fin n => (id (α := NDArray ℝ [m]) (Exp.exp A[i] * Ξ₀[i] / id (α := NDArray ℝ []) ((Exp.exp A[i] * Ξ₀[i]).sum 0))))


-- created on 2026-10-01
-- updated on 2026-12-25
