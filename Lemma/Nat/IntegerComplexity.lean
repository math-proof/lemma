module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.IntegerComplexity.Part3
public import Notation.Data.PNat
open Expr
open IntegerComplexity
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[complexity_spec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma main
  {n : ℕ⁺} :
-- imply
  Pred n (complexity n) := by
-- proof
  classical
  exact Nat.find_spec (Pred_nonempty n)


/--
[complexity_spec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.Expr.complexity_spec := @_root_.main


/--
[complexity_min_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma complexity_min_le_path
  {n : ℕ⁺}
  {m : ℕ}
-- given
  (hm : Pred n m) :
-- imply
  complexity n ≤ m := by
-- proof
  classical
  exact Nat.find_min' (Pred_nonempty n) hm


/--
[complexity_min_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.Expr.complexity_min_le := @_root_.complexity_min_le_path


/--
[exists_optimal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma exists_optimal_path
  {n : ℕ⁺} :
-- imply
  ∃ e : Expr, e.eval = (n : ℕ) ∧ e.count = complexity n :=
-- proof
  main n


/--
[exists_optimal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.Expr.exists_optimal := @_root_.exists_optimal_path


/--
[complexity_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma complexity_le_path
  {n : ℕ⁺}
  {e : Expr}
-- given
  (he : e.eval = (n : ℕ)) :
-- imply
  complexity n ≤ e.count :=
-- proof
  complexity_min_le_path n ⟨e, he, rfl⟩


/--
[complexity_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.Expr.complexity_le := @_root_.complexity_le_path


/--
[complexity_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma complexity_one_path
  :
-- imply
  complexity (1 : ℕ⁺) = 1 := by
-- proof
  apply Nat.le_antisymm
  · exact complexity_min_le_path _ ⟨.one, rfl, rfl⟩
  · obtain ⟨e, _, hcount⟩ := exists_optimal_path (1 : ℕ⁺)
    have hpos := e.count_pos
    omega


/--
[complexity_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.Expr.complexity_one := @_root_.complexity_one_path


/--
[complexity_add_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma complexity_add_le_path
  {a b : ℕ⁺} :
-- imply
  complexity (a + b) ≤ complexity a + complexity b := by
-- proof
  obtain ⟨ea, hea, hca⟩ := exists_optimal_path a
  obtain ⟨eb, heb, hcb⟩ := exists_optimal_path b
  have h : (Expr.add ea eb).eval = ((a + b : ℕ⁺) : ℕ) := by simp [hea, heb, PNat.add_coe]
  have hle := complexity_le_path h
  simp only [count_add, hca, hcb, ge_iff_le] at hle ⊢
  exact hle


/--
[complexity_add_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.Expr.complexity_add_le := @_root_.complexity_add_le_path


/--
[complexity_mul_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma complexity_mul_le_path
  {a b : ℕ⁺} :
-- imply
  complexity (a * b) ≤ complexity a + complexity b := by
-- proof
  obtain ⟨ea, hea, hca⟩ := exists_optimal_path a
  obtain ⟨eb, heb, hcb⟩ := exists_optimal_path b
  have h : (Expr.mul ea eb).eval = ((a * b : ℕ⁺) : ℕ) := by simp [hea, heb, PNat.mul_coe]
  have hle := complexity_le_path h
  simp only [count_mul, hca, hcb, ge_iff_le] at hle ⊢
  exact hle


/--
[complexity_mul_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.Expr.complexity_mul_le := @_root_.complexity_mul_le_path


/--
[count_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma count_pos_path
  {e : Expr} :
-- imply
  0 < e.count := by
-- proof
  induction e with
  | one => simp [count]
  | add a b iha ihb => simp only [count]; exact Nat.add_pos_left iha _
  | mul a b iha ihb => simp only [count]; exact Nat.add_pos_left iha _


/--
[count_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev count_pos := @_root_.count_pos_path


/--
[eval_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma eval_pos_path
  {e : Expr} :
-- imply
  0 < e.eval := by
-- proof
  induction e with
  | one => simp [eval]
  | add a b iha ihb => simp only [eval]; exact Nat.add_pos_left iha _
  | mul a b iha ihb => simp only [eval]; exact Nat.mul_pos iha ihb
open Expr


/--
[eval_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.Expr.eval_pos := @_root_.eval_pos_path


/--
[complexity_le_count](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma complexity_le_count_path
  {n : ℕ⁺}
  {e : Expr}
-- given
  (he : e.eval = (n : ℕ)) :
-- imply
  complexity n ≤ e.count :=
-- proof
  complexity_le_path he


/--
[complexity_le_count](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.complexity_le_count := @_root_.complexity_le_count_path


/--
[one_le_complexity](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma one_le_complexity_path
  {n : ℕ⁺} :
-- imply
  1 ≤ complexity n := by
-- proof
  obtain ⟨e, _, hcount⟩ := exists_optimal_path n
  have hpos := e.count_pos
  omega


/--
[one_le_complexity](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev IntegerComplexity.one_le_complexity := @_root_.one_le_complexity_path


/--
[eval_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma eval_one_eq_path
  :
-- imply
  (one : Expr).eval = 1 := by
-- proof
  apply IntegerComplexity.Expr.eval_one


/--
[eval_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev eval_one_eq := @_root_.eval_one_eq_path

/--
[count_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma count_one_eq_path
  :
-- imply
  (one : Expr).count = 1 := by
-- proof
  apply IntegerComplexity.Expr.count_one


/--
[count_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev count_one_eq := @_root_.count_one_eq_path

/--
[eval_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma eval_add_eq_path
  {a b : Expr} :
-- imply
  (add a b).eval = a.eval + b.eval := by
-- proof
  apply IntegerComplexity.Expr.eval_add a b


/--
[eval_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev eval_add_eq := @_root_.eval_add_eq_path

/--
[eval_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma eval_mul_eq_path
  {a b : Expr} :
-- imply
  (mul a b).eval = a.eval * b.eval := by
-- proof
  apply IntegerComplexity.Expr.eval_mul a b


/--
[eval_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev eval_mul_eq := @_root_.eval_mul_eq_path

/--
[count_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma count_add_eq_path
  {a b : Expr} :
-- imply
  (add a b).count = a.count + b.count := by
-- proof
  apply IntegerComplexity.Expr.count_add a b


/--
[count_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev count_add_eq := @_root_.count_add_eq_path

/--
[count_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma count_mul_eq_path
  {a b : Expr} :
-- imply
  (mul a b).count = a.count + b.count := by
-- proof
  apply IntegerComplexity.Expr.count_mul a b


/--
[count_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev count_mul_eq := @_root_.count_mul_eq_path

/--
[exists_expr_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma exists_expr_of_pos_eq_path
  {n : ℕ}
-- given
  (h : 0 < n) :
-- imply
  ∃ e : Expr, e.eval = n := by
-- proof
  apply IntegerComplexity.exists_expr_of_pos h


/--
[exists_expr_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev exists_expr_of_pos_eq := @_root_.exists_expr_of_pos_eq_path

/--
[exists_expr](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma exists_expr_eq_path
  {n : ℕ⁺} :
-- imply
  ∃ e : Expr, e.eval = n.val := by
-- proof
  apply IntegerComplexity.exists_expr n


/--
[exists_expr](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
public abbrev exists_expr_eq := @_root_.exists_expr_eq_path

/--
[Pred_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/IntegerComplexity.lean)
-/
@[path]
private lemma Pred_nonempty_eq_path
  {n : ℕ⁺} :
-- imply
  ∃ c, Pred n c := by
-- proof
  apply IntegerComplexity.Pred_nonempty n


-- created on 2026-10-20
-- updated on 2026-12-30