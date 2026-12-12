module
public import Initialize.Tactic.Attr.Basic
public import Def.InformationTheory.PrefixFree
open MathlibExt.InformationTheory


/--
[IsPrefixFree.eq_of_isPrefix](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/PrefixFree.lean)
-/
@[path]
private lemma main
  {c : α → List β}
  {a₁ a₂ : α}
-- given
  (h : IsPrefixFree c)
  (h₀ : List.IsPrefix (c a₁) (c a₂)) :
-- imply
  a₁ = a₂ := by
-- proof
  by_contra hne
  exact h hne h₀

/--
[IsPrefixFree.injective](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/PrefixFree.lean)
-/
@[path]
private lemma injective
  {c : α → List β}
-- given
  (h : IsPrefixFree c) :
-- imply
  c.Injective := by
-- proof
  intro a₁ a₂ heq
  by_contra hne
  exact h hne ⟨[], by simp [heq]⟩

/--
[IsPrefixFree.eq_of_mem_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/PrefixFree.lean)
-/
@[path]
private lemma eq_of_mem_nil
  {c : α → List β}
  {a₀ a : α}
-- given
  (h : IsPrefixFree c)
  (ha₀ : c a₀ = []) :
-- imply
  a = a₀ := by
-- proof
  by_contra hne
  apply h (fun heq => hne heq.symm) _
  rw [ha₀]
  exact ⟨_, rfl⟩


-- created on 2026-10-20
-- updated on 2026-12-12
