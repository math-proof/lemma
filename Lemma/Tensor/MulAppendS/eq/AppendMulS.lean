import Lemma.Bool.SEq.of.SEq.SEq
import Lemma.Bool.SEqBFnS.of.SEq.SEq
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.DataMul.eq.MulDataS
import Lemma.Tensor.DataAppend.as.AppendDataS
open Bool Tensor Vector


private lemma appendData
  [Mul α]
-- given
  (a c : List.Vector α n)
  (b d : List.Vector α m) :
-- imply
  (a ++ b) * (c ++ d) = a * c ++ b * d := by
-- proof
  apply Subtype.ext
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := c
  obtain ⟨d, hd⟩ := d
  apply List.zipWith_append
  rw [ha, hc]

/--
attribute generated:
- [path](?lemma=Tensor.MulAppendS.eq.AppendMulS)
- [comm](?lemma=Tensor.AppendMulS.eq.MulAppendS)
-/
@[path, comm]
private lemma main
  [Mul α]
-- given
  (A C : Tensor α (n :: s))
  (B D : Tensor α (m :: s)) :
-- imply
  Tensor.vstack A B * Tensor.vstack C D = Tensor.vstack (A * C) (B * D) := by
-- proof
  apply Eq.of.EqDataS
  apply Eq.of.SEq
  apply SEq.of.SEq.SEq (c := (A.data ++ B.data) * (C.data ++ D.data))
  ·
    rw [DataMul.eq.MulDataS]
    apply SEqBFnS.of.SEq.SEq
      (DataAppend.as.AppendDataS A B)
      (DataAppend.as.AppendDataS C D)
      (fun {n} (x y : List.Vector α n) => x * y)
  ·
    rw [appendData]
    rw [← DataMul.eq.MulDataS, ← DataMul.eq.MulDataS]
    exact DataAppend.as.AppendDataS (A * C) (B * D)

@[path, comm]
private lemma ndarray
  [Mul α]
-- given
  (A C : NDArray α (n :: s))
  (B D : NDArray α (m :: s)) :
-- imply
  NDArray.vstack A B * NDArray.vstack C D = NDArray.vstack (A * C) (B * D) := by
-- proof
  have hcast_mul {p q : ℕ} (h : p = q) (u v : Fin p → α) :
    cast (congrArg (fun n => Fin n → α) h) u *
    cast (congrArg (fun n => Fin n → α) h) v =
    cast (congrArg (fun n => Fin n → α) h) (u * v) := by
    subst h
    rfl
  have happ : (A.data ++ B.data) * (C.data ++ D.data) =
      A.data * C.data ++ B.data * D.data := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro k <;>
      simp only [HMul.hMul, Mul.mul, HAppend.hAppend,
        Fin.append_left, Fin.append_right]
  have hlen : (n :: s).prod + (m :: s).prod = ((n + m) :: s).prod := by
    simp [List.prod_cons, Nat.right_distrib]
  apply congrArg NDArray.mk
  funext i
  exact congrFun
    ((hcast_mul hlen (A.data ++ B.data) (C.data ++ D.data)).trans
      (congrArg (cast (congrArg (fun n => Fin n → α) hlen)) happ)) i


-- created on 2023-06-08
-- updated on 2026-12-13
