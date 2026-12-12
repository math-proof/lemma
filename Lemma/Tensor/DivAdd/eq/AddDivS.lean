import Lemma.Tensor.DataAdd.eq.AddDataS
import Lemma.Tensor.DataDiv.eq.DivDataS
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Eq.is.All_EqGetS
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.DivAdd.eq.AddDivS)
- [comm](?lemma=Tensor.AddDivS.eq.DivAdd)
-/
@[path, comm]
private lemma main
  [DivisionSemiring α]
-- given
  (A B C : Tensor α s) :
-- imply
  (A + B) / C = A / C + B / C := by
-- proof
  apply Eq.of.EqDataS
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  rw [DataDiv.eq.DivDataS, DataAdd.eq.AddDataS, GetDiv.eq.DivGetS.fin, GetAdd.eq.AddGetS.fin]
  rw [DataAdd.eq.AddDataS, GetAdd.eq.AddGetS.fin]
  rw [DataDiv.eq.DivDataS, DataDiv.eq.DivDataS]
  rw [GetDiv.eq.DivGetS.fin, GetDiv.eq.DivGetS.fin]
  apply add_div

@[path, comm]
private lemma ndarray
  [DivisionSemiring α]
-- given
  (A B C : NDArray α s) :
-- imply
  (A + B) / C = A / C + B / C := by
-- proof
  change (⟨(A.data + B.data) / C.data⟩ : NDArray α s) =
    ⟨A.data / C.data + B.data / C.data⟩
  congr 1
  funext i
  exact add_div (A.data i) (B.data i) (C.data i)


-- created on 2026-08-15
-- updated on 2026-12-12
