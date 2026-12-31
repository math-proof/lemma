import Def.Tensor.Tensor_Set.Nat.FinLength
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.FlattenMap.eq.MapFlatten
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.MapMap.eq.Map_Comp
import Lemma.Vector.RepeatMap.eq.MapRepeat
import Lemma.Vector.SplitAtMap.eq.MapSplitAt
open List Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.RepeatMap.eq.MapRepeat)
- [comm](?lemma=Tensor.MapRepeat.eq.RepeatMap)
-/
@[path, comm]
private lemma main
  {f : α → β}
-- given
  (X : Tensor α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.map f).repeat d n = (X.repeat d n).map f := by
-- proof
  apply Eq.of.EqDataS
  unfold Tensor.repeat Tensor.map
  have h_prod := (ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n).symm
  rw [MapCast.eq.Cast_Map.of.Eq h_prod]
  apply congrArg (cast (congrArg (List.Vector β) h_prod))
  rw [SplitAtMap.eq.MapSplitAt]
  rw [MapMap.eq.Map_Comp]
  have h_inner : ((X.data.splitAt ↑d).map fun v => List.Vector.repeat (v.map f) n) =
      ((X.data.splitAt ↑d).map fun v => (List.Vector.repeat v n).map f) := by
    congr 1
    funext v
    apply RepeatMap.eq.MapRepeat v f
  change ((X.data.splitAt ↑d).map fun v =>
      List.Vector.repeat (v.map f) n).flatten =
    ((((X.data.splitAt ↑d).map (List.Vector.repeat · n)).flatten).map f)
  rw [h_inner]
  conv_lhs =>
    arg 1
    rw [show (fun v => (v.repeat n).map f) = ((fun w => w.map f) ∘ (List.Vector.repeat · n)) from rfl]
    rw [Map_Comp.eq.MapMap]
  rw [FlattenMap.eq.MapFlatten]

@[path, comm]
private lemma ndarray
  {f : α → β}
-- given
  (X : NDArray α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.map f).repeat d n = (X.repeat d n).map f := by
-- proof
  apply congrArg NDArray.mk
  let rows := Function.splitAt X.data d
  have hprod := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n
  have hrep (v : Fin (s.drop d).prod → α) :
    Function.repeat (v.map f) n = Function.map (Function.repeat v n) f := by
    funext i
    simp [Function.repeat, Function.map, Function.replicate, Function.flatten]
  have hflat {a b : ℕ} (M : Fin a → Fin b → α) :
    Function.map (Function.flatten M) f =
      Function.flatten (fun i => Function.map (M i) f) := by
    funext i
    rfl
  have hcast {m p : ℕ} (h : m = p) (v : Fin m → α) :
    Function.map (cast (congrArg (fun k => Fin k → α) h) v) f =
      cast (congrArg (fun k => Fin k → β) h) (v.map f) := by
    cases h
    rfl
  change cast (congrArg (fun k => Fin k → β) hprod.symm)
      (Function.flatten (fun i => Function.repeat (Function.map (rows i) f) n)) =
    Function.map (cast (congrArg (fun k => Fin k → α) hprod.symm)
      (Function.flatten (fun i => Function.repeat (rows i) n))) f
  rw [hcast, hflat]
  have hrows : (fun i => Function.repeat (Function.map (rows i) f) n) =
      (fun i => Function.map (Function.repeat (rows i) n) f) := by
    funext i
    exact hrep (rows i)
  simp only [hrows]
  exact hprod.symm


-- created on 2026-08-16
-- updated on 2026-12-13
