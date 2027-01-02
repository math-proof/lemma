import Lemma.Bool.Cast.of.SEq.Eq
import Lemma.Vector.FlattenMap.eq.MapFlatten
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.MapMap.eq.Map_Comp
import Lemma.Vector.ResizeMap.eq.MapResize
import Lemma.Vector.SplitAtMap.eq.MapSplitAt
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool List Tensor Vector


@[path]
private lemma main
  [Zero α]
  {f : α → α → α}
-- given
  (h0 : ∀ b : α, f 0 b = 0)
  (X : Tensor α s)
  (B : Tensor α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.map (f · B.data[0])).resize d n = (X.resize d n).map (f · B.data[0]) := by
-- proof
  apply Eq.of.EqDataS
  unfold Tensor.resize Tensor.map
  let b := B.data[0]
  let r := n * (s.drop d.succ).prod
  have h_prod := (ProdSet.eq.MulProd_Mul_Prod.of.GtLength d.isLt n).symm
  rw [MapCast.eq.Cast_Map.of.Eq h_prod]
  apply congrArg (cast (congrArg (List.Vector α) h_prod))
  rw [SplitAtMap.eq.MapSplitAt]
  rw [MapMap.eq.Map_Comp]
  have h_inner : ((X.data.splitAt ↑d).map fun v => List.Vector.resize (v.map fun x => f x b) r) = ((X.data.splitAt ↑d).map fun v => (List.Vector.resize v r).map fun x => f x b) := by
    congr 1
    funext v
    apply ResizeMap.eq.MapResize (h0 b)
  change ((X.data.splitAt ↑d).map fun v => List.Vector.resize (v.map fun x => f x b) r).flatten = ((((X.data.splitAt ↑d).map (List.Vector.resize · r)).flatten).map fun y => f y b)
  rw [h_inner]
  conv_lhs =>
    arg 1
    rw [show (fun v => (v.resize r).map fun x => f x b) = ((fun w => w.map fun x => f x b) ∘ (List.Vector.resize · r)) from rfl]
    rw [Map_Comp.eq.MapMap]
  rw [FlattenMap.eq.MapFlatten]

@[path]
private lemma ndarray
  [Zero α]
  {f : α → α → α}
-- given
  (h0 : ∀ b : α, f 0 b = 0)
  (X : NDArray α s)
  (B : NDArray α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.map (f · B.data[0])).resize d n = (X.resize d n).map (f · B.data[0]) := by
-- proof
  apply ndarray_data_injective
  simp only [NDArray.resize, NDArray.map]
  let b := B.data[0]
  let r := n * (s.drop d.succ).prod
  have h_prod := (ProdSet.eq.MulProd_Mul_Prod.of.GtLength d.isLt n).symm
  change cast (congrArg (fun k => Fin k → α) h_prod)
      (Function.flatten fun i => Function.resize
        (Function.splitAt (fun i => f (X.data i) b) d i) r) =
    (cast (congrArg (fun k => Fin k → α) h_prod)
      (Function.flatten fun i => Function.resize (Function.splitAt X.data d i) r)).map (f · b)
  have h_mapcast (v : Fin ((s.take d).prod * r) → α) : (cast (congrArg (fun k => Fin k → α) h_prod) v).map (f · b) =
      cast (congrArg (fun k => Fin k → α) h_prod) (v.map (f · b)) := by
    apply Bool.Cast.of.SEq.Eq.left (Vector := fun k => Fin k → α)
      (n_a := (s.set d n).prod) (n_b := (s.take d).prod * r) (n := (s.set d n).prod) rfl
      (a := (cast (congrArg (fun k => Fin k → α) h_prod) v).map (f · b))
      (b := v.map (f · b))
    exact MapCast.as.Map.of.Eq.fun h_prod v (f · b)
  rw [h_mapcast]
  apply congrArg (cast (congrArg (fun k => Fin k → α) h_prod))
  have h_inner : (fun i => Function.resize (Function.splitAt (fun i => f (X.data i) b) d i) r) =
      (fun i => (Function.resize (Function.splitAt X.data d i) r).map (f · b)) := by
    funext i
    have h_split : Function.splitAt (fun i => f (X.data i) b) d i =
        (Function.splitAt X.data d i).map (f · b) := by
      funext j
      rfl
    rw [h_split]
    apply ResizeMap.eq.MapResize.fun (f := (f · b)) _ (Function.splitAt X.data d i) r
    exact h0 b
  rw [h_inner]
  funext k
  rfl


-- created on 2026-08-15
-- updated on 2026-12-11
