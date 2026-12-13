/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Dynamics/EventuallyPeriodicSequence.lean -/
module

public import Abbrev.Dynamics.EventuallyPeriodicSequence
public import Lemma.Set.EventuallyPeriodicSequence
public import Mathlib.Data.ZMod.Defs

open Set
public section

namespace MetaMathlibExt

example {α : Type*} (a : α) : IsEventuallyPeriodic (fun _ : ℕ => a) :=
  IsEventuallyPeriodic.of_periodic (p := 1) (by decide) fun _ => rfl

example {α : Type*} {u : ℕ → α} :
  IsUltimatelyPeriodic u = IsEventuallyPeriodic u :=
  rfl

example : IsEventuallyPeriodic (fun n : ℕ => ((n : ℕ) : ZMod 3)) :=
  IsEventuallyPeriodic.of_finite_orbit (F := (· + 1))
    (r := fun n : ℕ => ((n : ℕ) : ZMod 3)) fun n => Nat.cast_succ n

end MetaMathlibExt
