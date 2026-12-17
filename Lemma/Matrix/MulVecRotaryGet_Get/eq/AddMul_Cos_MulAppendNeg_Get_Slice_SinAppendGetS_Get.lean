import Lemma.Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend
open Fin List Matrix
open scoped Matrix


/--
2D rotary position encoding of one token. Token `k` sits at row `r[k]` and column `c[k]`, and `(θ[a][b]).rotary` is the half-split rotary matrix of that grid point, as in
[the 2D attention identity](?lemma=Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.rotary2d).

Applying that matrix is the plane rotation of one vector, as in
[the half-split identity](?lemma=Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend): the first half mixes with the negated second half through `sin`, and the second half mixes with the first. Planes are `(j, j + d)` with `d = d^r + d^c`.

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
  have : (d + d) ⊔
    (((⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)
      + (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)) ⊔ (d + d)) = d + d := by
    have h₁ : (⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
      simp only [Function.length, Int.natCast_one]
      rw [LengthSlice.eq.SubMin]
      omega
    have h₀ : (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
      simp only [Int.natCast_one]
      rw [LengthSlice.eq.SubMin]
      omega
    omega
  have : Fact ((d + d) ⊔
    (((⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)
      + (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)) ⊔ (d + d)) = d + d) := ⟨this⟩
  θ[r[k]][c[k]].rotary *ᵥ x =
    (x * (θ[r[k]][c[k]] ++ θ[r[k]][c[k]]).cos + (-x[d:] ++ x[:d]) * (θ[r[k]][c[k]] ++ θ[r[k]][c[k]]).sin : _) :=
-- proof
  MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend
    ((r[k] : ℝ) • «τ^{\color{magenta} r}» ++ (c[k] : ℝ) • «τ^{\color{magenta} c}») x

/--
3D rotary position encoding of one token. Token `k` sits at `(r[k], c[k], z[k])`, and `(θ[a][b][c]).rotary` is the half-split rotary matrix of that grid point.

Applying that matrix is the rotation of one vector, as in
[the half-split identity](?lemma=Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend): the first half mixes with the negated second half through `sin`, and the second half mixes with the first. Planes are `(j, j + d)` with `d = d^r + d^c + d^z`.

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
  have : (d + d) ⊔
    (((⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)
      + (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)) ⊔ (d + d)) = d + d := by
    have h₁ : (⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
      simp only [Function.length, Int.natCast_one]
      rw [LengthSlice.eq.SubMin]
      omega
    have h₀ : (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
      simp only [Int.natCast_one]
      rw [LengthSlice.eq.SubMin]
      omega
    omega
  have : Fact ((d + d) ⊔
    (((⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)
      + (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)) ⊔ (d + d)) = d + d) := ⟨this⟩
  θ[r[k]][c[k]][z[k]].rotary *ᵥ x =
    (x * (θ[r[k]][c[k]][z[k]] ++ θ[r[k]][c[k]][z[k]]).cos +
    (-x[d:] ++ x[:d]) * (θ[r[k]][c[k]][z[k]] ++ θ[r[k]][c[k]][z[k]]).sin : _) :=
-- proof
  MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend
    ((r[k] : ℝ) • «τ^{\color{magenta} r}» ++ (c[k] : ℝ) • «τ^{\color{magenta} c}» ++ (z[k] : ℝ) • «τ^{\color{magenta} z}») x


-- created on 2023-09-16
-- updated on 2026-12-17
