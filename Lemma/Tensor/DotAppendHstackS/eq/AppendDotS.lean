import Lemma.Tensor.AddAppendS.eq.AppendAddS
import Lemma.Tensor.DotAppendS.eq.AddDotS
import Lemma.Tensor.Dot_Hstack.eq.AppendDotS
import Lemma.Tensor.EqDot_0'0
import Lemma.Tensor.EqDot_Eye
import Def.Tensor.Tensor.Nat
open Tensor


@[path]
private lemma main
  [Semiring α] [CharZero α]
-- given
  (f : Fin (n + 1) → Tensor α [])
  (M : Tensor α [n, n]) :
-- imply
  ([i < n + 1] (f i)) ⬝ᵥ (Tensor.vstack (M.hstack (0 : Tensor α [n, 1])) ((0 : Tensor α [1, n]).hstack (eye 1))) =
    Tensor.vstack (id (α := Tensor α [n]) (([i < n] (f (i.castAdd 1))) ⬝ᵥ M)) ([_ < 1] (f (Fin.last n))) := by
-- proof
  let g : ℕ → Tensor α [] := fun i => if h : i < n + 1 then f ⟨i, h⟩ else (0 : Tensor α [])
  have hg1 : ∀ (i : Fin (n + 1)), g (i : ℕ) = f i := by
    intro i
    have h : (i : ℕ) < n + 1 := i.isLt
    have hg : g (i : ℕ) = f ⟨(i : ℕ), h⟩ := by
      dsimp only [g]
      exact dite_eq_left h
    rw [hg]
  have hg2 : ∀ (i : Fin n), g (i : ℕ) = f (i.castAdd 1) := by
    intro i
    have h : (i : ℕ) < n + 1 := by omega
    have hg : g (i : ℕ) = f ⟨(i : ℕ), h⟩ := by
      dsimp only [g]
      exact dite_eq_left h
    rw [hg]
    apply congrArg f
    apply Fin.ext
    simp
  have hg3 : ∀ (i : Fin 1), g (n + (i : ℕ)) = f (Fin.last n) := by
    intro i
    have hz : n + (i : ℕ) = n := by
      fin_cases i
      omega
    rw [hz]
    have h : n < n + 1 := by omega
    have hg : g n = f ⟨n, h⟩ := by
      dsimp only [g]
      exact dite_eq_left h
    rw [hg]
    apply congrArg f
    apply Fin.ext
    simp [Fin.val_last]
  have h1 : [i < n + 1] (f i) = [i < n + 1] (g i) := by
    exact congrArg (Stack (n + 1)) (funext hg1).symm
  have h2 := Stack.eq.AppendStackS (n := n) (j := 1) g
  have h3 : [i < n] (g i) = [i < n] (f (i.castAdd 1)) := by
    exact congrArg (Stack n) (funext hg2)
  have h4 : [i < 1] (g (n + i)) = [_ < 1] (f (Fin.last n)) := by
    exact congrArg (Stack 1) (funext hg3)
  have hsplit : [i < n + 1] (f i) = Tensor.vstack ([i < n] (f (i.castAdd 1))) ([_ < 1] (f (Fin.last n))) := by
    rw [h1, h2, h3, h4]
  rw [hsplit]
  let x := [i < n] (f (i.castAdd 1))
  let y := [_ < 1] (f (Fin.last n))
  let P := M.hstack (0 : Tensor α [n, 1])
  let Q := (0 : Tensor α [1, n]).hstack (eye 1)
  apply (DotAppendS.eq.AddDotS.vm x y P Q).trans
  have hx0 : x ⬝ᵥ (0 : Tensor α [n, 1]) = (0 : Tensor α [1]) := EqDot_0'0 x
  have hy0 : y ⬝ᵥ (0 : Tensor α [1, n]) = (0 : Tensor α [n]) := EqDot_0'0 y
  rw [Dot_Hstack.eq.AppendDotS, hx0, Dot_Hstack.eq.AppendDotS, hy0, EqDot_Eye.vm y]
  apply (AddAppendS.eq.AppendAddS _ _ _ _).trans
  simp only [id_eq, add_zero, zero_add]
  rfl

@[path]
private lemma ndarray
  [Semiring α] [CharZero α]
-- given
  (f : Fin (n + 1) → NDArray α [])
  (M : NDArray α [n, n]) :
-- imply
  ([i : n + 1] f[(i : ℕ)]'(i.isLt)) ⬝ᵥ (NDArray.vstack (M.hstack (0 : NDArray α [n, 1])) ((0 : NDArray α [1, n]).hstack (NDArray.eye 1))) =
    NDArray.vstack (id (α := NDArray α [n]) (([i : n] f[(i : ℕ)]'(by omega)) ⬝ᵥ M)) ([_ : 1] f[n]'(by omega)) := by
-- proof
  let g (i : ℕ) : NDArray α [] := if h : i < n + 1 then f ⟨i, h⟩ else (0 : NDArray α [])
  have hg1 : ∀ i : Fin (n + 1), g (i : ℕ) = f[(i : ℕ)]'(i.isLt) := by
    intro i
    have h : (i : ℕ) < n + 1 := i.isLt
    dsimp only [g]
    exact dite_eq_left h
  have hg2 : ∀ i : Fin n, g (i : ℕ) = f[(i : ℕ)]'(by omega) := by
    intro i
    have h : (i : ℕ) < n + 1 := by omega
    have hg : g (i : ℕ) = f ⟨(i : ℕ), h⟩ := by
      dsimp only [g]
      exact dite_eq_left h
    rw [hg]
    apply congrArg f
    apply Fin.ext
    simp
  have hg3 : ∀ i : Fin 1, g (n + (i : ℕ)) = f[n]'(by omega) := by
    intro i
    have hz : n + (i : ℕ) = n := by
      fin_cases i
      omega
    rw [hz]
    have h : n < n + 1 := by omega
    have hg : g n = f ⟨n, h⟩ := by
      dsimp only [g]
      exact dite_eq_left h
    rw [hg]
    apply congrArg f
    apply Fin.ext
    simp
  have h1 : [i : n + 1] f[(i : ℕ)]'(i.isLt) = [i : n + 1] (g i) := by
    exact congrArg (NDArray.Stack (n + 1)) (funext hg1).symm
  have h2 := Stack.eq.AppendStackS.ndarray (n := n) (j := 1) g
  have h3 : [i : n] (g i) = [i : n] f[(i : ℕ)]'(by omega) := by
    exact congrArg (NDArray.Stack n) (funext hg2)
  have h4 : [i : 1] (g (n + i)) = [_ : 1] f[n]'(by omega) := by
    exact congrArg (NDArray.Stack 1) (funext hg3)
  have hsplit : [i : n + 1] f[(i : ℕ)]'(i.isLt) = NDArray.vstack ([i : n] f[(i : ℕ)]'(by omega)) ([_ : 1] f[n]'(by omega)) := by
    rw [h1, h2, h3, h4]
  rw [hsplit]
  let x := [i : n] f[(i : ℕ)]'(by omega)
  let y := [_ : 1] f[n]'(by omega)
  let P := M.hstack (0 : NDArray α [n, 1])
  let Q := (0 : NDArray α [1, n]).hstack (NDArray.eye 1)
  apply (DotAppendS.eq.AddDotS.ndarray_vm x y P Q).trans
  have hx0 : x ⬝ᵥ (0 : NDArray α [n, 1]) = (0 : NDArray α [1]) := EqDot_0'0.ndarray x
  have hy0 : y ⬝ᵥ (0 : NDArray α [1, n]) = (0 : NDArray α [n]) := EqDot_0'0.ndarray y
  rw [Dot_Hstack.eq.AppendDotS.ndarray, hx0, Dot_Hstack.eq.AppendDotS.ndarray, hy0, EqDot_Eye.ndarray_vm y]
  apply (AddAppendS.eq.AppendAddS.ndarray _ _ _ _).trans
  simp only [id_eq, add_zero, zero_add]
  rfl


-- created on 2026-09-10
-- updated on 2026-12-31
