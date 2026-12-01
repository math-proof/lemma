module

public import Lean

@[expose] public section

/--
Under `n` pairs `(xᵢ, hᵢ)` as `x₀,h₀,…,xₙ₋₁,hₙ₋₁`, map bvars from an `n`-deep
Eventually body (`bvar k` = `xₙ₋₁₋ₖ`) to `bvar (2*k+1)`, and shift outer free bvars by `n`.
-/
partial def Lean.Expr.liftAeIffBVars (n : Nat) : Lean.Expr → Lean.Expr
  | .bvar i => if i < n then .bvar (2 * i + 1) else .bvar (i + n)
  | .app f a => .app (f.liftAeIffBVars n) (a.liftAeIffBVars n)
  | .lam n' t b bi => .lam n' (t.liftAeIffBVars n) (b.liftAeIffBVars n) bi
  | .forallE n' t b bi => .forallE n' (t.liftAeIffBVars n) (b.liftAeIffBVars n) bi
  | .letE n' t v b nd =>
      .letE n' (t.liftAeIffBVars n) (v.liftAeIffBVars n) (b.liftAeIffBVars n) nd
  | .mdata m e => .mdata m (e.liftAeIffBVars n)
  | .proj N i e => .proj N i (e.liftAeIffBVars n)
  | e => e
