module
public import Def.ListNat.Type
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section


/-- Row-major indexing, with the last axis varying fastest.
Adapted from [TorchLean Coord.equivFin](https://github.com/lean-dojo/TorchLean/blob/4da8d63bb7072b85f0b76188a965ed9668245e76/TorchLean/Tensor/Shape/Coord.lean#L132). -/
def List.equivFin (s : List Nat) : List.Size s ≃ Fin s.prod :=
  match s with
  | [] => (Equiv.equivPUnit (Fin 1)).symm
  | n :: t =>
    (Equiv.prodCongr (Equiv.refl (Fin n)) (List.equivFin t)).trans finProdFinEquiv
