import Lemma.Vector.Sub.eq.Add_Neg
import Lemma.Tensor.DataAdd.eq.AddData
import Lemma.Tensor.DataAdd.eq.AddDataS
import Lemma.Tensor.DataNeg.eq.NegData
import Lemma.Tensor.DataSub.eq.SubData
import Lemma.Tensor.Eq.is.EqDataS
open Vector Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sub.eq.Add_Neg)
- [comm](?lemma=Tensor.Add_Neg.eq.Sub)
-/
@[path, comm]
private lemma main
  [SubNegMonoid α]
-- given
  (X : Tensor α s)
  (a : α) :
-- imply
  X - a = X + -a := by
-- proof
  apply Eq.of.EqDataS
  rw [DataAdd.eq.AddData]
  rw [DataSub.eq.SubData]
  rw [Sub.eq.Add_Neg]

@[path, comm]
private lemma ndarray
  [SubNegMonoid α]
-- given
  (X : NDArray α s)
  (a : α) :
-- imply
  X - a = X + -a := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact sub_eq_add_neg (X.data i) a

@[path, comm]
private lemma nil
-- given
  (X Y : Tensor ℝ []) :
-- imply
  X - Y = Add.add X (-Y) := by
-- proof
  apply Eq.of.EqDataS
  ext i
  have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp i.isLt
  change (X.data - Y.data[0]).get i = (Add.add X (-Y)).data.get i
  erw [Vector.GetSub.eq.SubGet.fin (x := X.data) (a := Y.data[0]) (i := i)]
  erw [DataAdd.eq.AddDataS X (-Y)]
  erw [DataNeg.eq.NegData Y]
  erw [Vector.GetAdd.eq.AddGetS.fin (a := X.data) (b := -Y.data) (i := i)]
  erw [Vector.GetNeg.eq.NegGet.fin (x := Y.data) (i := i)]
  rw [sub_eq_add_neg (X.data.get i) Y.data[0]]
  apply congrArg (fun t => X.data.get i + -t)
  apply congrArg Y.data.get
  apply Fin.ext
  simp [hi]

@[path, comm]
private lemma ndarray_nil
-- given
  (X Y : NDArray ℝ []) :
-- imply
  X - Y = Add.add X (-Y) := by
-- proof
  apply congrArg NDArray.mk
  funext i
  change Fin 1 at i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact _root_.sub_eq_add_neg (X.data (0 : Fin 1)) (Y.data (0 : Fin 1))


-- created on 2025-12-04
-- updated on 2026-12-29
