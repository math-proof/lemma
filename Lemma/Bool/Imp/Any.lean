import Lemma.Bool.Imp_Any.All_Imp
import Lemma.Bool.All_Imp.All_Imp.Imp_Any
open Bool Nat


@[path]
private lemma main
  {p q : α → Prop}
-- given
  (h : ∀ x y, q x → q y) :
-- imply
  (∀ x, p x → q x) ↔ ((∃ x, p x) → ∃ x, q x) :=
-- proof
  ⟨Imp_Any.All_Imp, fun h' => All_Imp.All_Imp.Imp_Any.given h' h⟩


-- created on 2023-11-10
-- updated on 2026-12-15
