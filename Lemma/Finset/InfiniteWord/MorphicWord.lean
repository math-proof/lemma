module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.InfiniteWord.MorphicWord
open MetaMathlibExt
public section


/--
[IsMorphic.intro](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/MorphicWord.lean)
-/
@[path]
private lemma main
  [Finite A]
  {u : Nat → A}
  {coding : A → B}
  {w : Nat → B}
-- given
  (hPure : IsPureMorphic u)
  (hCode : ∀ n, w n = coding (u n)) :
-- imply
  IsMorphic u coding w :=
-- proof
  ⟨hPure, hCode⟩

/--
[IsMorphic.pure](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/MorphicWord.lean)
-/
@[path]
private lemma pure_aux
  [Finite A]
  {u : Nat → A}
  {coding : A → B}
  {w : Nat → B}
-- given
  (h : IsMorphic u coding w) :
-- imply
  IsPureMorphic u :=
-- proof
  h.1

/--
[IsMorphic.coding_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/MorphicWord.lean)
-/
@[path]
private lemma coding_eq_aux
  [Finite A]
  {u : Nat → A}
  {coding : A → B}
  {w : Nat → B}
  {n : ℕ}
-- given
  (h : IsMorphic u coding w) :
-- imply
  w n = coding (u n) :=
-- proof
  h.2 n

/--
[IsMorphic.ofPureMorphic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/MorphicWord.lean)
-/
@[path]
private lemma ofPureMorphic_aux
  [Finite A]
  {u : Nat → A}
-- given
  (hu : IsPureMorphic u) :
-- imply
  IsMorphic u id u :=
-- proof
  ⟨hu, fun _ => rfl⟩


lemma MetaMathlibExt.IsMorphic.intro
  [Finite A]
  {u : Nat → A}
  {coding : A → B}
  {w : Nat → B}
-- given
  (hPure : IsPureMorphic u)
  (hCode : ∀ n, w n = coding (u n)) :
-- imply
  IsMorphic u coding w :=
-- proof
  main hPure hCode


lemma MetaMathlibExt.IsMorphic.pure
  [Finite A]
  {u : Nat → A}
  {coding : A → B}
  {w : Nat → B}
-- given
  (h : IsMorphic u coding w) :
-- imply
  IsPureMorphic u :=
-- proof
  pure_aux h


lemma MetaMathlibExt.IsMorphic.coding_eq
  [Finite A]
  {u : Nat → A}
  {coding : A → B}
  {w : Nat → B}
  {n : ℕ}
-- given
  (h : IsMorphic u coding w) :
-- imply
  w n = coding (u n) :=
-- proof
  coding_eq_aux h


lemma MetaMathlibExt.IsMorphic.ofPureMorphic
  [Finite A]
  {u : Nat → A}
-- given
  (hu : IsPureMorphic u) :
-- imply
  IsMorphic u id u :=
-- proof
  ofPureMorphic_aux hu


-- created on 2026-10-20
-- updated on 2026-10-26
