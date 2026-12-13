import Lemma.Matrix.HEqualMulVecRotary
open Fin Matrix
open scoped Matrix


/--
2D rotary position encoding of one token. Token `k` sits at row `r[k]` and column `c[k]`, and `(θ[a][b]).rotary` is the half-split rotary matrix of that grid point, as in
[the 2D attention identity](?lemma=Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.rotary2d).

Applying that matrix is the plane rotation of one vector, as in
[the half-split identity](?lemma=Matrix.HEqualMulVecRotary): the first half mixes with the negated second half through `sin`, and the second half mixes with the first. Planes are `(j, j + d)` with `d = d^r + d^c`.

The usual schedule is `θ^r[a][j] = λ^r * a / b^r ^ (2j / d^r)`. Here that is weakened to `θ^r[a] = a • τ^r`, and likewise for the column.
-/
@[path]
private lemma main
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
-- given
  (r c : Fin n → Fin n)
  (k : Fin n)
  (x : Fin («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)) → ℝ) :
-- imply
  let d := «d^{\color{magenta} r}» + «d^{\color{magenta} c}»
  let θ (a b : Fin n) :=
    (a : ℝ) • «τ^{\color{magenta} r}» ++ (b : ℝ) • «τ^{\color{magenta} c}»
  θ[r[k]][c[k]].rotary *ᵥ x ＝
    x * (θ[r[k]][c[k]] ++ θ[r[k]][c[k]]).cos + (-x[d:] ++ x[:d]) * (θ[r[k]][c[k]] ++ θ[r[k]][c[k]]).sin :=
-- proof
  HEqualMulVecRotary
    ((r[k] : ℝ) • «τ^{\color{magenta} r}» ++ (c[k] : ℝ) • «τ^{\color{magenta} c}») x

/--
3D rotary position encoding of one token. Token `k` sits at `(r[k], c[k], z[k])`, and `(θ[a][b][c]).rotary` is the half-split rotary matrix of that grid point.

Applying that matrix is the rotation of one vector, as in
[the half-split identity](?lemma=Matrix.HEqualMulVecRotary): the first half mixes with the negated second half through `sin`, and the second half mixes with the first. Planes are `(j, j + d)` with `d = d^r + d^c + d^z`.

The usual schedule is `θ^r[a][j] = λ^r * a / b^r ^ (2j / d^r)`. Here that is weakened to `θ^r[a] = a • τ^r`, and likewise for the column and the vertical axis.
-/
@[path]
private lemma rotary3d
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» «d^{\color{magenta} z}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {«τ^{\color{magenta} z}» : Fin «d^{\color{magenta} z}» → ℝ}
-- given
  (r c z : Fin n → Fin n)
  (k : Fin n)
  (x : Fin («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)) → ℝ) :
-- imply
  let d := «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»
  let θ (a b c : Fin n) :=
    (a : ℝ) • «τ^{\color{magenta} r}» ++ (b : ℝ) • «τ^{\color{magenta} c}» ++ (c : ℝ) • «τ^{\color{magenta} z}»
  θ[r[k]][c[k]][z[k]].rotary *ᵥ x ＝
    x * (θ[r[k]][c[k]][z[k]] ++ θ[r[k]][c[k]][z[k]]).cos +
    (-x[d:] ++ x[:d]) * (θ[r[k]][c[k]][z[k]] ++ θ[r[k]][c[k]][z[k]]).sin :=
-- proof
  HEqualMulVecRotary
    ((r[k] : ℝ) • «τ^{\color{magenta} r}» ++ (c[k] : ℝ) • «τ^{\color{magenta} c}» ++
      (z[k] : ℝ) • «τ^{\color{magenta} z}») x


-- created on 2023-09-16
-- updated on 2026-12-13
