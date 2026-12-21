import Lemma.Nat.AddPowS.ne.Pow.Ge_5.Prime
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
open Nat


/--
Fermat's Last Theorem for positive natural numbers.

Adapted from [`fermat_last_theorem`](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_fermat_last_theorem.lean).

Read the downloaded open-source project `../fermats-last-theorem`.
Open the `sorryAx` link on the lemma page to locate the current `sorry`.
Replace it with the corresponding proof from the project, leaving a new `sorry`
for each subgoal you cannot yet prove.

Extract each private helper lemma into its own module under `Lemma/`.
Follow the applicable `AGENTS.md` instructions and import the new module
wherever the helper is used.

Ask the Def agent to place definitions under `Def/` and use `scripts/defPath.js`
to choose their module paths. Make each definition public so other lemmas can
import and reuse it.
-/
@[path]
private lemma main
  [NeZero (a : ℕ)] [NeZero (b : ℕ)] [NeZero (c : ℕ)]
  {n : ℕ}
-- given
  (h : n ≥ 3) :
-- imply
  a ^ n + b ^ n ≠ c ^ n := by
-- proof
  refine FermatLastTheorem.of_odd_primes ?_ n h a b c (NeZero.ne a) (NeZero.ne b) (NeZero.ne c)
  intro p hp p_odd
  if h₁ : p ≥ 5 then
    intro x y z hx hy hz
    have : NeZero x := ⟨hx⟩
    have : NeZero y := ⟨hy⟩
    have : NeZero z := ⟨hz⟩
    exact AddPowS.ne.Pow.Ge_5.Prime hp h₁
  else
    have := hp.two_le
    interval_cases p
    · exact absurd p_odd (by decide)
    · apply fermatLastTheoremThree
    · exact absurd hp (by decide)


-- created on 2021-08-26
-- updated on 2026-12-21
