import Lemma.Int.EqNegNeg
open Int


/--
attribute generated:
- [path](?lemma=Bool.Any.is.Any_UFnNeg)
- [comm](?lemma=Bool.Any.is.Any_UFnNeg)
- [mp](?lemma=Bool.Any.is.Any_UFnNeg)
- [mpr](?lemma=Bool.Any.is.Any_UFnNeg)
-/
@[path, comm, mp, mpr]
private lemma main
  [InvolutiveNeg α]
  {f : α → Prop} :
-- imply
  (∃ i, f i) ↔ (∃ i, f (-i)) := by
-- proof
  constructor
  <;>
    intro h
  <;>
    obtain ⟨i, hi⟩ := h
  <;>
    use -i
  .
    simpa [EqNegNeg] using hi


-- created on 2018-07-10
