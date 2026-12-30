module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.EgyptianFraction
open scoped BigOperators
open EgyptianFraction
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[denominator_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma denominator_ge_two_path3
  {n : ℕ}
  {a : Fin n → ℕ}
  {i : Fin n}
-- given
  (h : IsNondecreasingEgyptian a) :
-- imply
  2 ≤ a i :=
-- proof
  h.1 i


/--
[denominator_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsNondecreasingEgyptian.denominator_ge_two := @_root_.main


/--
[monotone](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma monotone_path2
  {n : ℕ}
  {a : Fin n → ℕ}
-- given
  (h : IsNondecreasingEgyptian a) :
-- imply
  Monotone a :=
-- proof
  h.2


/--
[monotone](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsNondecreasingEgyptian.monotone := @_root_.monotone_path


/--
[denominator_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma denominator_ge_two_path3
  {n : ℕ}
  {a : Fin n → ℕ}
  {i : Fin n}
-- given
  (h : IsNondecreasingEgyptian a) :
-- imply
  2 ≤ a i :=
-- proof
  h.1 i


/--
[denominator_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsStrictEgyptian.denominator_ge_two := @_root_.denominator_ge_two_path


/--
[strictMono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma strictMono_path2
  {n : ℕ}
  {a : Fin n → ℕ}
-- given
  (h : IsStrictEgyptian a) :
-- imply
  StrictMono a :=
-- proof
  h.2


/--
[strictMono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsStrictEgyptian.strictMono := @_root_.strictMono_path


/--
[toIsNondecreasingEgyptian](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma toIsNondecreasingEgyptian_path
  {n : ℕ}
  {a : Fin n → ℕ}
-- given
  (h : IsStrictEgyptian a) :
-- imply
  IsNondecreasingEgyptian a :=
-- proof
  ⟨h.1, h.strictMono.monotone⟩


/--
[toIsNondecreasingEgyptian](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsStrictEgyptian.toIsNondecreasingEgyptian := @_root_.toIsNondecreasingEgyptian_path


/--
[nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma nonempty_path2
  {n : ℕ}
  {target : ℝ}
  {a : Fin n → ℕ}
-- given
  (h : IsNondecreasingUnderapproximation target a) :
-- imply
  0 < n :=
-- proof
  h.1


/--
[nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsNondecreasingUnderapproximation.nonempty := @_root_.nonempty_path


/--
[target_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma target_pos_path2
  {n : ℕ}
  {target : ℝ}
  {a : Fin n → ℕ}
-- given
  (h : IsNondecreasingUnderapproximation target a) :
-- imply
  0 < target :=
-- proof
  h.2.1


/--
[target_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsNondecreasingUnderapproximation.target_pos := @_root_.target_pos_path


/--
[isNondecreasingEgyptian](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma isNondecreasingEgyptian_path
  {n : ℕ}
  {target : ℝ}
  {a : Fin n → ℕ}
-- given
  (h : IsNondecreasingUnderapproximation target a) :
-- imply
  IsNondecreasingEgyptian a :=
-- proof
  h.2.2.1


/--
[isNondecreasingEgyptian](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsNondecreasingUnderapproximation.isNondecreasingEgyptian := @_root_.isNondecreasingEgyptian_path


/--
[denominator_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma denominator_ge_two_path3
  {n : ℕ}
  {a : Fin n → ℕ}
  {i : Fin n}
-- given
  (h : IsNondecreasingEgyptian a) :
-- imply
  2 ≤ a i :=
-- proof
  h.1 i


/--
[denominator_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsNondecreasingUnderapproximation.denominator_ge_two := @_root_.denominator_ge_two_path2


/--
[monotone](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma monotone_path2
  {n : ℕ}
  {a : Fin n → ℕ}
-- given
  (h : IsNondecreasingEgyptian a) :
-- imply
  Monotone a :=
-- proof
  h.2


/--
[monotone](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsNondecreasingUnderapproximation.monotone := @_root_.monotone_path2


/--
[sum_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma sum_lt_path2
  {n : ℕ}
  {target : ℝ}
  {a : Fin n → ℕ}
-- given
  (h : IsNondecreasingUnderapproximation target a) :
-- imply
  ∑ i, ((a i : ℝ)⁻¹) < target :=
-- proof
  h.2.2.2


/--
[sum_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsNondecreasingUnderapproximation.sum_lt := @_root_.sum_lt_path


/--
[nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma nonempty_path2
  {n : ℕ}
  {target : ℝ}
  {a : Fin n → ℕ}
-- given
  (h : IsNondecreasingUnderapproximation target a) :
-- imply
  0 < n :=
-- proof
  h.1


/--
[nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsStrictUnderapproximation.nonempty := @_root_.nonempty_path2


/--
[target_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma target_pos_path2
  {n : ℕ}
  {target : ℝ}
  {a : Fin n → ℕ}
-- given
  (h : IsNondecreasingUnderapproximation target a) :
-- imply
  0 < target :=
-- proof
  h.2.1


/--
[target_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsStrictUnderapproximation.target_pos := @_root_.target_pos_path2


/--
[isStrictEgyptian](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma isStrictEgyptian_path
  {n : ℕ}
  {target : ℝ}
  {a : Fin n → ℕ}
-- given
  (h : IsStrictUnderapproximation target a) :
-- imply
  IsStrictEgyptian a :=
-- proof
  h.2.2.1


/--
[isStrictEgyptian](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsStrictUnderapproximation.isStrictEgyptian := @_root_.isStrictEgyptian_path


/--
[denominator_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma denominator_ge_two_path3
  {n : ℕ}
  {a : Fin n → ℕ}
  {i : Fin n}
-- given
  (h : IsNondecreasingEgyptian a) :
-- imply
  2 ≤ a i :=
-- proof
  h.1 i


/--
[denominator_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsStrictUnderapproximation.denominator_ge_two := @_root_.denominator_ge_two_path3


/--
[strictMono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma strictMono_path2
  {n : ℕ}
  {a : Fin n → ℕ}
-- given
  (h : IsStrictEgyptian a) :
-- imply
  StrictMono a :=
-- proof
  h.2


/--
[strictMono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsStrictUnderapproximation.strictMono := @_root_.strictMono_path2


/--
[sum_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma sum_lt_path2
  {n : ℕ}
  {target : ℝ}
  {a : Fin n → ℕ}
-- given
  (h : IsNondecreasingUnderapproximation target a) :
-- imply
  ∑ i, ((a i : ℝ)⁻¹) < target :=
-- proof
  h.2.2.2


/--
[sum_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
public abbrev EgyptianFraction.IsStrictUnderapproximation.sum_lt := @_root_.sum_lt_path2


/--
[toIsNondecreasingUnderapproximation](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/EgyptianFraction.lean)
-/
@[path]
private lemma toIsNondecreasingUnderapproximation_path
  {n : ℕ}
  {target : ℝ}
  {a : Fin n → ℕ}
-- given
  (h : IsStrictUnderapproximation target a) :
-- imply
  IsNondecreasingUnderapproximation target a :=
-- proof
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.monotone⟩, h.2.2.2⟩


-- created on 2026-10-20
-- updated on 2026-12-30