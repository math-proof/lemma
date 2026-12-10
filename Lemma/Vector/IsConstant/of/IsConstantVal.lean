import Instance.Data.Vector.Basic
import Def.FunctionFin.List
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Instance.Data.Fin.Constant
import Lemma.List.All_Eq_HeadD.of.IsConstant
open List


@[path]
private lemma main
  {s : List.Vector α n}
-- given
  (h : s.val is constant) :
-- imply
  s is constant :=
-- proof
  h

@[path]
private lemma Fun
  {s : Fin n → α}
-- given
  (h : s.val is constant) :
-- imply
  s is constant := by
-- proof
  cases n with
  | zero =>
    exact fun i => Fin.elim0 i
  | succ n =>
    have h_head := All_Eq_HeadD.of.IsConstant h s[0]
    have h_all := List.forall_mem_ofFn_iff.mp h_head
    intro i j
    have hi := h_all i
    have hj := h_all j
    simpa [Function.val] using hi.trans hj.symm


-- created on 2024-07-01
-- updated on 2026-12-10
