import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Interval.Finset.Fin
import Def.SimpleGraph.SimeqSimeqS.Simeq
open MathlibExt.Combinatorics.SimpleGraph.FruchtWanted


/--
[frucht_of_card_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Frucht.lean)
-/
private lemma frucht_of_card_le_one [Group G] [Fintype G]
-- given
  (h : Fintype.card G ≤ 1) :
-- imply
  ∃ (n : ℕ) (Γ : SimpleGraph (Fin n)), Nonempty (G ≃* (Γ ≃g Γ)) :=
-- proof
  ⟨1, ⊥, ⟨{
    toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := fun _ => (Fintype.card_le_one_iff_subsingleton.mp h).elim _ _
    right_inv := fun _ => RelIso.ext fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => RelIso.ext fun _ => Subsingleton.elim _ _
  }⟩⟩

/--
[frucht](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Frucht.lean)
-/
@[path]
private lemma main
  [Group G] [Fintype G] [DecidableEq G] :
-- imply
  ∃ (n : ℕ) (Γ : SimpleGraph (Fin n)), Nonempty (G ≃* (Γ ≃g Γ)) := by
-- proof
  if h : Fintype.card G ≤ 1 then
    exact frucht_of_card_le_one h
  else
    let N := Fintype.card G
    let e : G ≃ Fin N := Fintype.equivFin G
    let V := G ⊕ (G × Fin N)
    let f : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    exact ⟨Fintype.card V, (fruchtGraph N e).comap ⇑f.symm,
      ⟨(fruchtMulEquiv N e (by omega)).trans
        (graphAutComapEquiv f.symm (fruchtGraph N e)).symm⟩⟩


-- created on 2026-10-20
-- updated on 2026-12-28
