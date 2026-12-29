module
@[expose] public section
open Lean


/-- Measure slot of `𝔼[xs: π | ys]`: a head applied to arguments, e.g. `M θ` or `(M θ)`.
It is `term:max` followed by `term:max` arguments, none of which may start with `|`: a plain `term` slot
would let the application parser read `|y …` as Mathlib's `|x|` abs and fail instead of stopping before
the `| ys` of the bracket. (A parenthesised measure is still accepted, and an abs argument can be written
`(|c|)`.) The forms where the measure is followed directly by `]` take a full `term`. -/
syntax expectMeasure := term:max (ppSpace !"|" term:max)*

/-- The measure term of an `expectMeasure` slot: `f a b` ↦ the application `f a b`. -/
meta def Lean.TSyntax.measure (π : TSyntax `expectMeasure) : MacroM Term :=
  match π with
  | `(expectMeasure| $f:term $[$args:term]*) =>
    if args.isEmpty then pure f else `($f $args*)
  | _ => Macro.throwUnsupported
