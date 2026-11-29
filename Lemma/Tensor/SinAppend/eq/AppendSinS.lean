import Theorem.Data.Tensor.Functions
import Lemma.Tensor.MapAppend.eq.AppendMapS
open Tensor


/--
Sine distributes over vertical block concatenation.
-/
@[path, comm]
private lemma main
  [Sin α]
-- given
  (A : Tensor α (n :: s))
  (B : Tensor α (m :: s)) :
-- imply
  (Tensor.vstack A B).sin = Tensor.vstack A.sin B.sin :=
-- proof
  MapAppend.eq.AppendMapS A B Sin.sin


-- created on 2023-06-08
-- updated on 2026-10-26
