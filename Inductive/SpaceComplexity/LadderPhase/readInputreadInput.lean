module
public import Mathlib.Tactic.DeriveFintype
set_option backward.isDefEq.respectTransparency false
@[expose] public section


namespace SpaceComplexity

/-- The phases of the linear-space NTM that decides `LADDER_DFA`.
- `readInput`: reading and buffering the input pair `⟨u, v⟩` from the tape.
- `searchFwd`: nondeterministically guessing the next rung of the ladder.
- `searchBack`: moving the head back to the working area between rungs.
- `accepted` / `rejected`: terminal states. -/
public inductive LadderPhase
  | readInput | searchFwd | searchBack | accepted | rejected
  deriving DecidableEq, Fintype

end SpaceComplexity
