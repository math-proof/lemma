import Def.Tensor.Tensor_Set.Nat.FinLength
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.FlattenMap.eq.MapFlatten
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.MapMap.eq.Map_Comp
import Lemma.Vector.RepeatMap.eq.MapRepeat
import Lemma.Vector.SplitAtMap.eq.MapSplitAt
open List Tensor Vector


@[path]
private lemma main
-- given
  (f : α → α → α)
  (X : Tensor α s)
  (B : Tensor α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.map (f · B.data[0])).repeat d n = (X.repeat d n).map (f · B.data[0]) := by
-- proof
  apply Eq.of.EqDataS
  unfold Tensor.repeat Tensor.map
  let b := B.data[0]
  have h_prod := (ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n).symm
  rw [MapCast.eq.Cast_Map.of.Eq h_prod]
  apply congrArg (cast (congrArg (List.Vector α) h_prod))
  rw [SplitAtMap.eq.MapSplitAt]
  rw [MapMap.eq.Map_Comp]
  have h_inner : ((X.data.splitAt ↑d).map fun v => List.Vector.repeat (v.map fun x => f x b) n) = ((X.data.splitAt ↑d).map fun v => (List.Vector.repeat v n).map fun x => f x b) := by
    congr 1
    funext v
    apply RepeatMap.eq.MapRepeat v (f · b)
  change ((X.data.splitAt ↑d).map fun v =>
      List.Vector.repeat (v.map fun x => f x b) n).flatten = ((((X.data.splitAt ↑d).map (List.Vector.repeat · n)).flatten).map fun y => f y b)
  rw [h_inner]
  conv_lhs =>
    arg 1
    rw [show (fun v => (v.repeat n).map fun x => f x b) = ((fun w => w.map fun x => f x b) ∘ (List.Vector.repeat · n)) from rfl]
    rw [Map_Comp.eq.MapMap]
  rw [FlattenMap.eq.MapFlatten]

@[path]
private lemma ndarray
-- given
  (f : α → α → α)
  (X : NDArray α s)
  (B : NDArray α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.map (f · (B.data ⟨0, by simp⟩))).repeat d n =
    (X.repeat d n).map (f · (B.data ⟨0, by simp⟩)) := by
-- proof
  apply congrArg NDArray.mk
  let g : α → α := (f · (B.data ⟨0, by simp⟩))
  let rows := Function.splitAt X.data d
  have hprod := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n
  have hrep (v : Fin (s.drop d).prod → α) :
    Function.repeat (v.map g) n = Function.map (Function.repeat v n) g := by
    funext i
    simp [Function.repeat, Function.map, Function.replicate, Function.flatten]
  have hflat {a b : ℕ} (M : Fin a → Fin b → α) :
    Function.map (Function.flatten M) g =
      Function.flatten (fun i => Function.map (M i) g) := by
    funext i
    rfl
  have hcast {m p : ℕ} (h : m = p) (v : Fin m → α) :
    Function.map (cast (congrArg (fun k => Fin k → α) h) v) g =
      cast (congrArg (fun k => Fin k → α) h) (v.map g) := by
    cases h
    rfl
  change cast (congrArg (fun k => Fin k → α) hprod.symm)
      (Function.flatten (fun i => Function.repeat (Function.map (rows i) g) n)) =
    Function.map (cast (congrArg (fun k => Fin k → α) hprod.symm)
      (Function.flatten (fun i => Function.repeat (rows i) n))) g
  rw [hcast, hflat]
  have hrows : (fun i => Function.repeat (Function.map (rows i) g) n) =
      (fun i => Function.map (Function.repeat (rows i) n) g) := by
    funext i
    exact hrep (rows i)
  simp only [hrows]
  exact hprod.symm


-- created on 2026-08-15
-- updated on 2026-12-13
