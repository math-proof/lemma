module

public meta import Lean
public import Notation.Fun

public meta section

open Lean


syntax (name := closedSlice) "slice% " term:max ", " term:max : term

open Elab Term Meta in
/-- Dispatch closed slices of finite functions when their defining module is imported.
That module already imports this syntax through the list definitions. -/
@[term_elab closedSlice]
meta def elabClosedSlice : TermElab := fun stx expectedType? =>
  match stx with
  | `(slice% $x, $s) => do
    let finiteSlice := `Function.getSliceFin
    if (← getEnv).contains finiteSlice then
      let saved ← saveState
      let type? ← try
          let receiver ← withoutErrToSorry <| elabTerm x none
          -- `whnf`, not `whnfR`: `Matrix` is a semireducible `def` (`m → n → α`).
          pure (some (← whnf (← instantiateMVars (← inferType receiver))))
        catch _ => pure none
      saved.restore
      if let some type := type? then
        if type.isMVar then tryPostpone
        if let .forallE _ domain body _ := type then
          if !body.hasLooseBVars && (← whnfR domain).isAppOfArity ``Fin 1 then
            return ← elabTerm (← `($(mkIdent finiteSlice) $x $s)) expectedType?
    elabTerm (← `(($x).getSlice $s)) expectedType?
  | _ => throwUnsupportedSyntax

syntax:max term noWs "[:" withoutPosition(term:60) "]" : term

macro_rules
  | `($x[:$stop]) => `(slice% $x, ⟨(0 : ℤ), ($stop : ℤ), (1 : ℤ)⟩)

syntax:max term noWs "[::" withoutPosition(term:60) "]" : term



macro_rules
  | `($x[::$step]) => `(($x).getSlice ⟨(if $step < 0 then -1 else 0 : ℤ), (if $step < 0 then -($x).length.succ else ($x).length : ℤ), ($step : ℤ)⟩)

syntax:max term noWs "[" withoutPosition(term:60) ":" withoutPosition(term:80) ":]" : term



macro_rules
  | `($x[$start :$stop]) => `(slice% $x, ⟨($start : ℤ), ($stop : ℤ), (1 : ℤ)⟩)
  | `($x[$start :$stop :]) => `(slice% $x, ⟨($start : ℤ), ($stop : ℤ), (1 : ℤ)⟩)

syntax:max term noWs "[:" withoutPosition(term:60) ":" withoutPosition(term:60) "]" : term



macro_rules
  | `($x[:$stop :$step]) => `(slice% $x, ⟨(if $step < 0 then -1 else 0 : ℤ), ($stop : ℤ), ($step : ℤ)⟩)

syntax:max term noWs "[" withoutPosition(term:60) "::" withoutPosition(term:60) "]" : term



macro_rules
  | `($x[$start ::$step]) => `(($x).getSlice ⟨($start : ℤ), (if $step < 0 then -($x).length.succ else ($x).length : ℤ), ($step : ℤ)⟩)

syntax:max term noWs "[" withoutPosition(term:60) ":" withoutPosition(term:60) ":" withoutPosition(term:60) "]" : term



macro_rules
  | `($x[$start :$stop :$step]) => `(slice% $x, ⟨($start : ℤ), ($stop : ℤ), ($step : ℤ)⟩)

declare_syntax_cat slice_arg

syntax withoutPosition(term:60) : slice_arg

syntax withoutPosition(term:60) ":" : slice_arg

syntax ":" withoutPosition(term:60) : slice_arg

syntax "::" withoutPosition(term:60) : slice_arg

syntax withoutPosition(term:60) ":" withoutPosition(term:60) : slice_arg

syntax withoutPosition(term:60) ":" withoutPosition(term:60) ":" : slice_arg

syntax ":" withoutPosition(term:60) ":" withoutPosition(term:60) : slice_arg

syntax withoutPosition(term:68) "::" withoutPosition(term:60) : slice_arg

syntax withoutPosition(term:60) ":" withoutPosition(term:60) ":" withoutPosition(term:60) : slice_arg

syntax:max term noWs "[" slice_arg "," slice_arg,+ "]" : term



macro_rules
  | `($x[ $first, $rest,* ]) => do
    let indices := #[first] ++ rest
    let mut x := x
    for idx in indices do
      x ←
        match idx with
        | `(slice_arg| $t:term) =>
          `($x[$t])
        | `(slice_arg| $start:term :) =>
          `($x[$start :])
        | `(slice_arg| :$stop) =>
          `($x[:$stop])
        | `(slice_arg| ::$step) =>
          `($x[::$step])
        | `(slice_arg| $start:term : $stop)
        | `(slice_arg| $start:term : $stop :) =>
          `($x[$start :$stop])
        | `(slice_arg| : $stop:term : $step) =>
          `($x[: $stop :$step])
        | `(slice_arg| $start:term :: $step:term) =>
          `($x[$start :: $step])
        | `(slice_arg| $start:term : $stop : $step)  =>
          `($x[$start :$stop :$step])
        | _ =>
          Macro.throwUnsupported
    return x
