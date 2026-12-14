module

public import Structure.Data.List.Slice
public import Init.Data.Int.Basic
public import Mathlib.Data.Nat.Notation
public meta import Mathlib.Tactic.TypeStar
public meta import Lean.Elab.Term
public meta import Lean.Elab.Term.TermElabM
public meta import Lean.Elab.Exception
public meta import Lean.PrettyPrinter.Delaborator.Basic

@[expose] public section

open Lean

/-- Open-ended `x[t:]` (elaborator-owned). Avoids importing cyclic
`Syntax.Data.List` ↔ `Def.Data.List.List`. `Syntax.Data.List` should drop its duplicate of
this one form; closed-slice syntax stays there. -/
syntax:max term noWs "[" withoutPosition(term:60) ":]" : term

open Elab Term Meta in
/-- `r[t:]` on a bare `ℕ → α` or a list is elaborated by `Syntax.Data.List`; this elaborator
only declines, so that elaborator runs. -/
@[term_elab «term__[_:]»]
meta def Fun.elabGetSliceFrom : TermElab := fun _ _ => throwUnsupportedSyntax

/-- Slicing of a function `ℕ → β`, dispatched on its value type `β`. The random-variable
instance stays in `Def.Probability.Process.HiddenMarkovSequence.Part2`. -/
class FunSlice (β : Type*) where
  Out : Slice → Type*
  slice : (ℕ → β) → (s : Slice) → Out s

/-- `f[a:b]` for `f : ℕ → α`: the vector `(f a, …, f (b-1)) : Fin (b - a) → α`. -/
instance (priority := low) {α : Type*} : FunSlice α where
  Out s := Fin (s.stop.toNat - s.start.toNat) → α
  slice f s := fun i => f (i.val + s.start.toNat)

/-- Python slicing of a function on `ℕ` (`f[:n]`, `f[a:b]`). Only unit step is supported. -/
def Function.getSlice {β : Type*} [FunSlice β] (x : ℕ → β) (s : Slice) : FunSlice.Out β s :=
  FunSlice.slice x s

/-- Closed-slice infoview sugar needs `Syntax.Data.List` slice forms; skip here to stay
cycle-free. Prefer importing that module at use sites that care about `f[a:b]` pretty-printing. -/
@[app_unexpander Function.getSlice]
meta def Function.getSlice.unexpand : PrettyPrinter.Unexpander
  | _ => throw ()

/-- NumPy-style top-left block: `y[:i, :j]` for `y : ℕ → ℕ → α`. -/
def Function.getSlice2 {α : Type*} (y : ℕ → ℕ → α) (rows cols : ℕ) :
    Fin rows → Fin cols → α :=
  fun i j => y i j

/-- Rows `[:rowStop]` and columns `[colStart:]` of `A : Fin n → Fin n → α`. -/
def Function.slicePrefixSuffix {n : ℕ} {α : Type*}
    (A : Fin n → Fin n → α) (rowStop colStart : ℕ)
    (hr : rowStop ≤ n) (hc : colStart ≤ n) :
    Fin rowStop → Fin (n - colStart) → α :=
  fun i j => A ⟨i, by omega⟩ ⟨colStart + j, by omega⟩

/-- Rows `[rowStart:]` and columns `[:colStop]` of `A : Fin n → Fin n → α`. -/
def Function.sliceSuffixPrefix {n : ℕ} {α : Type*}
    (A : Fin n → Fin n → α) (rowStart colStop : ℕ)
    (hr : rowStart ≤ n) (hc : colStop ≤ n) :
    Fin (n - rowStart) → Fin colStop → α :=
  fun i j => A ⟨rowStart + i, by omega⟩ ⟨j, by omega⟩

/-- NumPy `x[:i, :j]` / `x[:i,:j]` (elaborator-owned; `[:n]` alone stays in `Syntax.Data.List`).
Closest nested form `x[0:i, 0:j]` still expands via `Syntax.Data.List` to `(x[0:i])[0:j]`,
which is not the 2D top-left block — prefer `x[:i, :j]` or `getSlice2`. -/
syntax:max term noWs "[:" withoutPosition(term:60) "," ":" withoutPosition(term:60) "]" : term

/-- NumPy `A[:r, c:]`: rows before `r`, columns from `c`. -/
syntax:max (priority := high + 1) term noWs "[:" withoutPosition(term:60) "," withoutPosition(term:60) ":]" : term

/-- NumPy `A[r:, :c]`: rows from `r`, columns before `c`. -/
syntax:max (priority := high + 1) term noWs "[" withoutPosition(term:60) ":," ":" withoutPosition(term:60) "]" : term

open Elab Term Meta in
/-- `y[:i, :j]` → `Function.getSlice2`. -/
@[term_elab «term__[:_,:_]»]
meta def Fun.elabGetSlice2 : TermElab := fun stx expectedType? =>
  match stx with
  | `($x[:$rows, :$cols]) => do elabTerm (← `(Function.getSlice2 $x $rows $cols)) expectedType?
  | _ => throwUnsupportedSyntax

open Elab Term Meta in
/-- `A[:r, c:]` → `Function.slicePrefixSuffix`. `A[r:, :c]` → `Function.sliceSuffixPrefix`. -/
elab_rules : term
  | `($x[:$r, $c :]) => do
    elabTerm (← `(Function.slicePrefixSuffix $x $r $c (by omega) (by omega))) none
  | `($x[$r :, :$c]) => do
    elabTerm (← `(Function.sliceSuffixPrefix $x $r $c (by omega) (by omega))) none

@[app_unexpander Function.slicePrefixSuffix]
meta def Function.slicePrefixSuffix.unexpand : PrettyPrinter.Unexpander
  | `($_ $A $r $c $_ $_) => `($A[:$r, $c :])
  | _ => throw ()

@[app_unexpander Function.sliceSuffixPrefix]
meta def Function.sliceSuffixPrefix.unexpand : PrettyPrinter.Unexpander
  | `($_ $A $r $c $_ $_) => `($A[$r :, :$c])
  | _ => throw ()

/-- Flip `y[:i, :j] : Fin i → Fin j → Ω → α` to an `Ω`-first random matrix
(so it can sit next to `y[i][:j] : Ω → Fin j → α` as an IndepFun operand). -/
instance {r c : ℕ} {Ω α : Type*} :
    Coe (Fin r → Fin c → Ω → α) (Ω → Fin r → Fin c → α) where
  coe f := fun ω i j => f i j ω

instance {r c : ℕ} {Ω α : Type*} :
    CoeFun (Fin r → Fin c → Ω → α) (fun _ => Ω → Fin r → Fin c → α) where
  coe f := fun ω i j => f i j ω
