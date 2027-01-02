import Lemma.Bool.Cast.of.SEq.Eq
import Lemma.Vector.FlattenMap.eq.MapFlatten
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.MapMap.eq.Map_Comp
import Lemma.Vector.ResizeMap.eq.MapResize
import Lemma.Vector.SplitAtMap.eq.MapSplitAt
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool List Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.ResizeMap.eq.MapResize)
- [comm](?lemma=Tensor.MapResize.eq.ResizeMap)
-/
@[path, comm]
private lemma main
  [Zero α] [Zero β]
  {f : α → β}
-- given
  (h0 : f 0 = 0)
  (X : Tensor α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.map f).resize d n = (X.resize d n).map f := by
-- proof
  apply Eq.of.EqDataS
  unfold Tensor.resize Tensor.map
  let r := n * (s.drop d.succ).prod
  have h_prod := (ProdSet.eq.MulProd_Mul_Prod.of.GtLength d.isLt n).symm
  rw [MapCast.eq.Cast_Map.of.Eq h_prod]
  apply congrArg (cast (congrArg (List.Vector β) h_prod))
  rw [SplitAtMap.eq.MapSplitAt]
  rw [MapMap.eq.Map_Comp]
  have h_inner :
    ((X.data.splitAt ↑d).map fun v => List.Vector.resize (v.map f) r) =
        ((X.data.splitAt ↑d).map fun v => (List.Vector.resize v r).map f) := by
    congr 1
    funext v
    apply ResizeMap.eq.MapResize h0
  change
    ((X.data.splitAt ↑d).map fun v => List.Vector.resize (v.map f) r).flatten =
        ((((X.data.splitAt ↑d).map (List.Vector.resize · r)).flatten).map f)
  rw [h_inner]
  conv_lhs =>
    arg 1
    rw [show (fun v => (v.resize r).map f) = ((fun w => w.map f) ∘ (List.Vector.resize · r)) from rfl]
    rw [Map_Comp.eq.MapMap]
  rw [FlattenMap.eq.MapFlatten]

@[path, comm]
private lemma ndarray
  [Zero α] [Zero β]
  {f : α → β}
-- given
  (h0 : f 0 = 0)
  (X : NDArray α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.map f).resize d n = (X.resize d n).map f := by
-- proof
  apply ndarray_data_injective
  simp only [NDArray.resize, NDArray.map]
  let r := n * (s.drop d.succ).prod
  have h_prod := (ProdSet.eq.MulProd_Mul_Prod.of.GtLength d.isLt n).symm
  change cast (congrArg (fun k => Fin k → β) h_prod)
      (Function.flatten fun i => Function.resize
        (Function.splitAt (fun i => f (X.data i)) d i) r) =
    (cast (congrArg (fun k => Fin k → α) h_prod)
      (Function.flatten fun i => Function.resize (Function.splitAt X.data d i) r)).map f
  have h_mapcast (v : Fin ((s.take d).prod * r) → α) :
    (cast (congrArg (fun k => Fin k → α) h_prod) v).map f =
      cast (congrArg (fun k => Fin k → β) h_prod) (v.map f) := by
    apply Bool.Cast.of.SEq.Eq.left (Vector := fun k => Fin k → β)
      (n_a := (s.set d n).prod) (n_b := (s.take d).prod * r)
      (n := (s.set d n).prod) rfl
      (a := (cast (congrArg (fun k => Fin k → α) h_prod) v).map f)
      (b := v.map f)
    exact MapCast.as.Map.of.Eq.fun h_prod v f
  rw [h_mapcast]
  apply congrArg (cast (congrArg (fun k => Fin k → β) h_prod))
  have h_inner :
    (fun i => Function.resize (Function.splitAt (fun i => f (X.data i)) d i) r) =
      (fun i => (Function.resize (Function.splitAt X.data d i) r).map f) := by
    funext i
    have h_split : Function.splitAt (fun i => f (X.data i)) d i =
        (Function.splitAt X.data d i).map f := by
      funext j
      rfl
    rw [h_split]
    apply ResizeMap.eq.MapResize.fun (f := f) _ (Function.splitAt X.data d i) r
    exact h0
  rw [h_inner]
  funext k
  rfl


-- created on 2026-08-17
-- updated on 2026-12-11
