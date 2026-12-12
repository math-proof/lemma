import Lemma.Tensor.DataDiv.eq.DivDataS
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData1'1
import Lemma.Vector.Div.eq.One.of.All_Ne_0
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Div.eq.One.of.All_Ne_0)
- [fin 1](?lemma=Tensor.Div.eq.One.of.All_Ne_0.fin)
-/
@[path, fin 1]
private lemma main
  [GroupWithZero α]
  {X : Tensor α s}
-- given
  (h : ∀ i : Fin s.prod, X.data[i] ≠ 0) :
-- imply
  X / X = 1 := by
-- proof
  apply Eq.of.EqDataS
  rw [DataDiv.eq.DivDataS]
  rw [EqData1'1]
  apply Div.eq.One.of.All_Ne_0 h

@[path]
private lemma ndarray
  [GroupWithZero α]
  {X : NDArray α s}
-- given
  (h : ∀ i : Fin s.prod, X.data i ≠ 0) :
-- imply
  X / X = 1 := by
-- proof
  change (⟨X.data / X.data⟩ : NDArray α s) = 1
  congr 1
  funext i
  exact div_self (h i)


-- created on 2025-11-28
-- updated on 2026-12-12
