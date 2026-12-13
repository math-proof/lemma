import Lemma.Bool.Not.EqToNat_0
import Lemma.Bool.Eq_0.of.Cond
open Bool


@[path]
private lemma invert
  [Decidable p] :
-- imply
  Bool.toNat p = 0 ↔ ¬p :=
-- proof
  ⟨Not.EqToNat_0.invert, Eq_0.of.Cond.invert.given⟩

@[path]
private lemma main
  [Decidable p] :
-- imply
  Bool.toNat p = 0 ↔ ¬p :=
-- proof
  invert


-- created on 2023-11-05
-- updated on 2026-12-14
