module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.InfiniteWord.SquareFreeWord
open MetaMathlibExt


/--
[isSquareFreeWord_iff_inits_tails](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/SquareFreeWord.lean)
-/
@[path]
private lemma main
  {w : List α} :
-- imply
  IsSquareFreeWord w ↔
    ∀ s ∈ w.tails.flatMap List.inits, ∀ x ∈ s.inits, x ≠ [] → s ≠ x ++ x := by
-- proof
  constructor
  ·
    intro hw s hs x _ hx heq
    rw [List.mem_flatMap] at hs
    obtain ⟨t, ht, hs⟩ := hs
    exact hw s (((List.mem_inits s t).mp hs).isInfix.trans
      ((t.mem_tails w).mp ht).isInfix) ⟨x, hx, heq⟩
  ·
    intro h s hs ⟨x, hx, heq⟩
    rw [List.infix_iff_prefix_suffix] at hs
    obtain ⟨t, hst, htw⟩ := hs
    refine h s ?_ x ((List.mem_inits x s).mpr ⟨x, heq.symm⟩) hx heq
    rw [List.mem_flatMap]
    exact ⟨t, (t.mem_tails w).mpr htw, (List.mem_inits s t).mpr hst⟩

/--
[IsSquareFreeWord.of_isInfix](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/SquareFreeWord.lean)
-/
@[path]
private lemma of_isInfix
  {u v : List α}
-- given
  (hv : IsSquareFreeWord v)
  (h : u.IsInfix v) :
-- imply
  IsSquareFreeWord u := by
-- proof
  intro s hs
  exact hv s (hs.trans h)


-- created on 2026-10-20
-- updated on 2026-12-12
