module
public import Initialize.Tactic.Attr.Basic
public import Def.Dynamics.EventuallyPeriodicSequence
open MetaMathlibExt


public abbrev MetaMathlibExt.IsEventuallyPeriodic.of_periodic
  {u : ℕ → α}
  {p : ℕ}
-- given
  (hp : p > 0)
  (h : ∀ n : ℕ, u (n + p) = u n) :
-- imply
  IsEventuallyPeriodic u :=
-- proof
  ⟨p, 0, hp, fun n _ => h n⟩

public abbrev MetaMathlibExt.IsEventuallyPeriodic.of_finite_orbit
  [Finite S]
  {F : S → S}
  {r : ℕ → S}
-- given
  (h : ∀ n, r (n + 1) = F (r n)) :
-- imply
  IsEventuallyPeriodic r := by
-- proof
  obtain ⟨x, y, hne, hxy⟩ := Finite.exists_ne_map_eq_of_infinite r
  wlog hlt : x < y generalizing x y
  · exact this y x hne.symm hxy.symm (by omega)
  refine ⟨y - x, x, by omega, fun n hn => ?_⟩
  refine Nat.le_induction (by simpa [Nat.add_sub_cancel' hlt.le] using hxy.symm)
    (fun n _ ih => ?_) n hn
  rw [show n + 1 + (y - x) = n + (y - x) + 1 by omega, h, h, ih]

public abbrev MetaMathlibExt.IsEventuallyPeriodic.of_witness
  {u : ℕ → α}
  {p n₀ : ℕ}
-- given
  (hp : p > 0)
  (h : ∀ n : ℕ, n₀ ≤ n → u (n + p) = u n) :
-- imply
  IsEventuallyPeriodic u :=
-- proof
  ⟨p, n₀, hp, h⟩

public abbrev MetaMathlibExt.IsEventuallyPeriodic.witness_spec
  {u : ℕ → α}
-- given
  (h : IsEventuallyPeriodic u) :
-- imply
  ∃ p n₀ : ℕ, p > 0 ∧ ∀ n : ℕ, n₀ ≤ n → u (n + p) = u n :=
-- proof
  h


/--
[IsEventuallyPeriodic.of_periodic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/EventuallyPeriodicSequence.lean)
-/
@[path]
private lemma main
  {u : ℕ → α}
  {p : ℕ}
-- given
  (hp : p > 0)
  (h : ∀ n : ℕ, u (n + p) = u n) :
-- imply
  IsEventuallyPeriodic u :=
-- proof
  MetaMathlibExt.IsEventuallyPeriodic.of_periodic hp h

/--
[IsEventuallyPeriodic.of_finite_orbit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/EventuallyPeriodicSequence.lean)
-/
@[path]
private lemma of_finite_orbit
  [Finite S]
  {F : S → S}
  {r : ℕ → S}
-- given
  (h : ∀ n, r (n + 1) = F (r n)) :
-- imply
  IsEventuallyPeriodic r :=
-- proof
  MetaMathlibExt.IsEventuallyPeriodic.of_finite_orbit h

/--
[IsEventuallyPeriodic.of_witness](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/EventuallyPeriodicSequence.lean)
-/
@[path]
private lemma of_witness
  {u : ℕ → α}
  {p n₀ : ℕ}
-- given
  (hp : p > 0)
  (h : ∀ n : ℕ, n₀ ≤ n → u (n + p) = u n) :
-- imply
  IsEventuallyPeriodic u :=
-- proof
  MetaMathlibExt.IsEventuallyPeriodic.of_witness hp h

/--
[IsEventuallyPeriodic.witness_spec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/EventuallyPeriodicSequence.lean)
-/
@[path]
private lemma witness_spec
  {u : ℕ → α}
-- given
  (h : IsEventuallyPeriodic u) :
-- imply
  ∃ p n₀ : ℕ, p > 0 ∧ ∀ n : ℕ, n₀ ≤ n → u (n + p) = u n :=
-- proof
  MetaMathlibExt.IsEventuallyPeriodic.witness_spec h


-- created on 2026-10-20
-- updated on 2026-12-13
