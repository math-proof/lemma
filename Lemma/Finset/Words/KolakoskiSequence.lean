module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Words.KolakoskiSequence
open MetaMathlibExt
open IsKolakoski
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
@[path]
private lemma main
  {K : ℕ → ℕ}
-- given
  (h : IsKolakoski K) :
-- imply
  K 1 = 1 :=
-- proof
  h.1


/--
[one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
public abbrev MetaMathlibExt.IsKolakoski.one := @_root_.main


/--
[value_eq_one_or_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
@[path]
private lemma value_eq_one_or_two_path
  {K : ℕ → ℕ}
  {n : ℕ}
-- given
  (h : IsKolakoski K)
  (hn : 1 ≤ n) :
-- imply
  K n = 1 ∨ K n = 2 :=
-- proof
  h.2.1 n hn


/--
[value_eq_one_or_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
public abbrev MetaMathlibExt.IsKolakoski.value_eq_one_or_two := @_root_.value_eq_one_or_two_path


/--
[eq_on_block](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
@[path]
private lemma eq_on_block_path
  {K : ℕ → ℕ}
  {n i : ℕ}
-- given
  (h : IsKolakoski K)
  (hn : 1 ≤ n)
  (hstart : kolakoskiBlockStart K n ≤ i)
  (hend : i < kolakoskiBlockStart K n + K n) :
-- imply
  K i = if n % 2 = 1 then 1 else 2 :=
-- proof
  h.2.2 n hn i hstart hend


/--
[eq_on_block](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
public abbrev MetaMathlibExt.IsKolakoski.eq_on_block := @_root_.eq_on_block_path


/--
[two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
@[path]
private lemma two_path
  {K : ℕ → ℕ}
-- given
  (h : IsKolakoski K) :
-- imply
  K 2 = 2 := by
-- proof
  have hpositive : 0 < K 2 := by
    obtain hK | hK <;> simp [hK] := h.value_eq_one_or_two (n := 2) (by decide)
  have hblock := h.eq_on_block (n := 2) (i := kolakoskiBlockStart K 2)
    (by decide) le_rfl (Nat.lt_add_of_pos_right hpositive)
  simpa [kolakoskiBlockStart, h.one] using hblock


/--
[two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
public abbrev MetaMathlibExt.IsKolakoski.two := @_root_.two_path


/--
[three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
@[path]
private lemma three_path
  {K : ℕ → ℕ}
-- given
  (h : IsKolakoski K) :
-- imply
  K 3 = 2 := by
-- proof
  have hblock := h.eq_on_block (n := 2) (i := 3) (by decide)
    (by simp [kolakoskiBlockStart, h.one])
    (by simp [kolakoskiBlockStart, h.one, h.two])
  simpa using hblock


/--
[three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
public abbrev MetaMathlibExt.IsKolakoski.three := @_root_.three_path


/--
[four](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/KolakoskiSequence.lean)
-/
@[path]
private lemma four_path
  {K : ℕ → ℕ}
-- given
  (h : IsKolakoski K) :
-- imply
  K 4 = 1 := by
-- proof
  have hblock := h.eq_on_block (n := 3) (i := 4) (by decide)
    (by simp [kolakoskiBlockStart, h.one, h.two])
    (by simp [kolakoskiBlockStart, h.one, h.two, h.three])
  simpa using hblock


-- created on 2026-10-20
-- updated on 2026-12-30