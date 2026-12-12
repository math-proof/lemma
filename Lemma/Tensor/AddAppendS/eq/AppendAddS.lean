import Lemma.Bool.SEq.of.SEq.SEq
import Lemma.Bool.SEqBFnS.of.SEq.SEq
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.DataAdd.eq.AddDataS
import Lemma.Tensor.DataAppend.as.AppendDataS
import Lemma.Vector.AddAppendS.eq.AppendAddS
open Bool Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.AddAppendS.eq.AppendAddS)
- [comm](?lemma=Tensor.AppendAddS.eq.AddAppendS)
-/
@[path, comm]
private lemma main
  [Add α]
-- given
  (A C : Tensor α (n :: s))
  (B D : Tensor α (m :: s)) :
-- imply
  Tensor.vstack A B + Tensor.vstack C D = Tensor.vstack (A + C) (B + D) := by
-- proof
  apply Eq.of.EqDataS
  apply Eq.of.SEq
  apply SEq.of.SEq.SEq (c := A.data ++ B.data + (C.data ++ D.data))
  ·
    rw [DataAdd.eq.AddDataS]
    apply SEqBFnS.of.SEq.SEq
      (DataAppend.as.AppendDataS A B)
      (DataAppend.as.AppendDataS C D)
      (fun {n} (x y : List.Vector α n) => x + y)
  ·
    rw [Vector.AddAppendS.eq.AppendAddS]
    rw [← DataAdd.eq.AddDataS, ← DataAdd.eq.AddDataS]
    exact DataAppend.as.AppendDataS (A + C) (B + D)

@[path, comm]
private lemma ndarray
  [Add α]
-- given
  (A C : NDArray α (n :: s))
  (B D : NDArray α (m :: s)) :
-- imply
  NDArray.vstack A B + NDArray.vstack C D = NDArray.vstack (A + C) (B + D) := by
-- proof
  have hcast_add {p q : ℕ} (h : p = q) (u v : Fin p → α) :
    cast (congrArg (fun n => Fin n → α) h) u +
    cast (congrArg (fun n => Fin n → α) h) v =
    cast (congrArg (fun n => Fin n → α) h) (u + v) := by
    subst h
    rfl
  have happ : Fin.append A.data B.data + Fin.append C.data D.data =
      Fin.append (A.data + C.data) (B.data + D.data) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro k <;>
      simp only [HAdd.hAdd, Add.add, Fin.append_left, Fin.append_right]
  have hlen : (n :: s).prod + (m :: s).prod = ((n + m) :: s).prod := by
    simp [List.prod_cons, Nat.right_distrib]
  apply congrArg NDArray.mk
  funext i
  exact congrFun
    ((hcast_add hlen (Fin.append A.data B.data) (Fin.append C.data D.data)).trans
      (congrArg (cast (congrArg (fun n => Fin n → α) hlen)) happ)) i


-- created on 2018-08-04
-- updated on 2026-12-12
