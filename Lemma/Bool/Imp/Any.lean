import Lemma.Nat.Imp_Any.All_Function
import Lemma.Bool.Imp.of.Imp.Any
open Bool Nat


@[path]
private lemma main
  {p q : α → Prop}
-- given
  (h : ∀ x y, q x → q y) :
-- imply
  (∀ x, p x → q x) ↔ ((∃ x, p x) → ∃ x, q x) :=
-- proof
  ⟨Imp_Any.All_Function, fun h' => Imp.of.Imp.Any.given h' h⟩


-- created on 2023-11-10
