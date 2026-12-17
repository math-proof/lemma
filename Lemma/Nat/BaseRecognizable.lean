module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.BaseRecognizable
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MetaMathlibExt


/--
[baseWordValue_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma main
  {k : ℕ} :
-- imply
  baseWordValue ([] : List (Fin k)) = 0 :=
-- proof
  rfl

/--
[foldl_baseValue](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma foldl_baseValue
  {k : ℕ}
-- given
  (w : List (Fin k))
  (a : ℕ) :
-- imply
  w.foldl (fun value digit ↦ value * k + digit.val) a =
    a * k ^ w.length + baseWordValue w := by
-- proof
  induction w generalizing a with
  | nil => simp [baseWordValue]
  | cons d w ih =>
    have h : baseWordValue (d :: w) =
        w.foldl (fun value digit ↦ value * k + digit.val) d.val := by
      simp [baseWordValue]
    rw [List.foldl_cons, ih, h]
    rw [ih]
    simp only [List.length_cons, pow_succ]
    ring

/--
[baseWordValue_append](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma baseWordValue_append
  {k : ℕ}
  {u v : List (Fin k)} :
-- imply
  baseWordValue (u ++ v) =
    baseWordValue u * k ^ v.length + baseWordValue v := by
-- proof
  simp only [baseWordValue, List.foldl_append]
  exact foldl_baseValue v _

/--
[isCanonicalBaseWord_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma isCanonicalBaseWord_nil
  {k : ℕ} :
-- imply
  IsCanonicalBaseWord ([] : List (Fin k)) :=
-- proof
  trivial

/--
[isCanonicalBaseWord_cons](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma isCanonicalBaseWord_cons
  {k : ℕ}
  {d : Fin k}
  {w : List (Fin k)} :
-- imply
  IsCanonicalBaseWord (d :: w) ↔ d.val ≠ 0 :=
-- proof
  Iff.rfl

/--
[IsCanonicalBaseWord.append](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma append
  {k : ℕ}
  {u v : List (Fin k)}
-- given
  (h₀ : IsCanonicalBaseWord u)
  (h₁ : u ≠ []) :
-- imply
  IsCanonicalBaseWord (u ++ v) := by
-- proof
  cases u with
  | nil => exact (h₁ rfl).elim
  | cons d u => simpa [IsCanonicalBaseWord] using h₀

/--
[baseWordValue_reverse_digits](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma baseWordValue_reverse_digits
  {k : ℕ}
  {l : List ℕ}
-- given
  (h : k ≥ 2)
  (h₀ : ∀ d ∈ l, d < k) :
-- imply
  baseWordValue (l.reverse.map fun d ↦
    (⟨d % k, Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_two h)⟩ : Fin k)) =
    Nat.ofDigits k l := by
-- proof
  induction l with
  | nil => simp [baseWordValue]
  | cons d l ih =>
    rw [List.reverse_cons, List.map_append, baseWordValue_append]
    simp only [List.map_singleton, List.length_singleton, pow_one]
    rw [ih (fun e he ↦ h₀ e (by simp [he]))]
    simp [Nat.mod_eq_of_lt (h₀ d (by simp)), Nat.ofDigits, baseWordValue]
    ring

/--
[baseDigits_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma baseDigits_zero
  {k : ℕ}
-- given
  (h : k ≥ 2) :
-- imply
  baseDigits h 0 = [] := by
-- proof
  simp [baseDigits]

/--
[baseWordValue_baseDigits](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma baseWordValue_baseDigits
  {k n : ℕ}
-- given
  (h : k ≥ 2) :
-- imply
  baseWordValue (baseDigits h n) = n := by
-- proof
  rw [baseDigits, baseWordValue_reverse_digits h]
  · exact Nat.ofDigits_digits k n
  ·
    intro d hd
    exact Nat.digits_lt_base (by omega) hd

/--
[baseDigits_length](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma baseDigits_length
  {k n : ℕ}
-- given
  (h : k ≥ 2) :
-- imply
  (baseDigits h n).length = (Nat.digits k n).length := by
-- proof
  simp [baseDigits]

/--
[baseDigits_ne_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma baseDigits_ne_nil
  {k n : ℕ}
-- given
  (h : k ≥ 2)
  (h₀ : n ≠ 0) :
-- imply
  baseDigits h n ≠ [] := by
-- proof
  simp [baseDigits, Nat.digits_eq_nil_iff_eq_zero, h₀]

/--
[isCanonicalBaseWord_baseDigits](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma isCanonicalBaseWord_baseDigits
  {k : ℕ}
-- given
  (h : k ≥ 2)
  (n : ℕ) :
-- imply
  IsCanonicalBaseWord (baseDigits h n) := by
-- proof
  if hn : n = 0 then
    subst n
    simp [baseDigits, IsCanonicalBaseWord]
  else
    have hd : Nat.digits k n ≠ [] := by
      simpa [Nat.digits_eq_nil_iff_eq_zero] using hn
    have hdr : (Nat.digits k n).reverse ≠ [] := by simpa
    rw [baseDigits]
    cases hrev : (Nat.digits k n).reverse with
    | nil => simp_all
    | cons d ds =>
      simp only [List.map_cons, IsCanonicalBaseWord]
      have hdlast : d = (Nat.digits k n).getLast hd := by
        have := List.head_reverse (l := Nat.digits k n) hdr
        simpa [hrev] using this
      rw [Nat.mod_eq_of_lt (Nat.digits_lt_base (by omega)
        (hdlast.symm ▸ List.getLast_mem hd))]
      simpa [hdlast] using Nat.getLast_digit_ne_zero k hn

/--
[on](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/BaseRecognizable.lean)
-/
@[path]
private lemma on_eq
  {k : ℕ} :
-- imply
  baseWordValue ([] : List (Fin k)) = 0 :=
-- proof
  main


public abbrev MetaMathlibExt.baseWordValue_nil
  {k : ℕ} :
  baseWordValue ([] : List (Fin k)) = 0 :=
  _root_.main

public abbrev MetaMathlibExt.foldl_baseValue {k : ℕ} (w : List (Fin k)) (a : ℕ) :
  w.foldl (fun value digit ↦ value * k + digit.val) a =
    a * k ^ w.length + baseWordValue w :=
  _root_.foldl_baseValue w a

public abbrev MetaMathlibExt.baseWordValue_append
  {k : ℕ}
  {u v : List (Fin k)} :
  baseWordValue (u ++ v) =
    baseWordValue u * k ^ v.length + baseWordValue v :=
  _root_.baseWordValue_append

public abbrev MetaMathlibExt.isCanonicalBaseWord_nil
  {k : ℕ} :
  IsCanonicalBaseWord ([] : List (Fin k)) :=
  _root_.isCanonicalBaseWord_nil

public abbrev MetaMathlibExt.isCanonicalBaseWord_cons
  {k : ℕ}
  {d : Fin k}
  {w : List (Fin k)} :
  IsCanonicalBaseWord (d :: w) ↔ d.val ≠ 0 :=
  _root_.isCanonicalBaseWord_cons

public abbrev MetaMathlibExt.IsCanonicalBaseWord.append
  {k : ℕ}
  {u v : List (Fin k)}
  (hu : IsCanonicalBaseWord u)
  (hne : u ≠ []) :
  IsCanonicalBaseWord (u ++ v) :=
  _root_.append hu hne

public abbrev MetaMathlibExt.baseWordValue_reverse_digits {k : ℕ} (hk : 2 ≤ k)
  (ds : List ℕ) (hds : ∀ d ∈ ds, d < k) :
  baseWordValue (ds.reverse.map fun d ↦ (⟨d % k, Nat.mod_lt _ (by omega)⟩ : Fin k)) =
    Nat.ofDigits k ds :=
  _root_.baseWordValue_reverse_digits (l := ds) hk hds

public abbrev MetaMathlibExt.baseDigits_zero
  {k : ℕ}
  (hk : 2 ≤ k) :
  baseDigits hk 0 = [] :=
  _root_.baseDigits_zero hk

public abbrev MetaMathlibExt.baseWordValue_baseDigits
  {k n : ℕ}
  (hk : 2 ≤ k) :
  baseWordValue (baseDigits hk n) = n :=
  _root_.baseWordValue_baseDigits hk

public abbrev MetaMathlibExt.baseDigits_length
  {k n : ℕ}
  (hk : 2 ≤ k) :
  (baseDigits hk n).length = (Nat.digits k n).length :=
  _root_.baseDigits_length hk

public abbrev MetaMathlibExt.baseDigits_ne_nil
  {k n : ℕ}
  (hk : 2 ≤ k)
  (hn : n ≠ 0) :
  baseDigits hk n ≠ [] :=
  _root_.baseDigits_ne_nil hk hn

public abbrev MetaMathlibExt.isCanonicalBaseWord_baseDigits
  {k : ℕ}
  (hk : 2 ≤ k)
  (n : ℕ) :
  IsCanonicalBaseWord (baseDigits hk n) :=
  _root_.isCanonicalBaseWord_baseDigits hk n

public abbrev MetaMathlibExt.on_eq
  {k : ℕ} :
  baseWordValue ([] : List (Fin k)) = 0 :=
  _root_.on_eq


-- created on 2026-10-20
-- updated on 2026-12-17
