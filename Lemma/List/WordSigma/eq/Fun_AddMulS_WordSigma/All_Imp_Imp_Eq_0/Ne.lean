module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.CoxeterGroup.PosOfAscentProof
open CoxeterGroup


/--
[wordSigma_of_supported_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/PosOfAscentProof.lean)
-/
@[path]
private lemma wordSigma_of_supported_two_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B}
  {h₀ : List B}
  {v : B → ℝ}
-- given
  (h₁ : s ≠ t)
  (h₂ : ∀ u, u ≠ s → u ≠ t → v u = 0) :
-- imply
  wordSigma M h₀ v = fun u => v s * wordSigma M h₀ (e s) u + v t * wordSigma M h₀ (e t) u := by
-- proof
  apply CoxeterGroup.wordSigma_of_supported_two M s t h₁ h₀ v h₂

/--
[pos_of_ascent_case_b](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/PosOfAscentProof.lean)
-/
@[path]
private lemma pos_of_ascent_case_b_eq
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {h₃ : CoxeterSystem M W}
  {n : ℕ}
  {h₄ : List B}
  {s t : B}
-- given
  (h₅ : ∀ m < n, ∀ (h₀ : List B) (s : B), h₀.length = m → h₃.IsReduced h₀ → h₃.length (h₃.wordProd h₀ * h₃.simple s) > h₃.length (h₃.wordProd h₀) → IsPositive (wordSigma M h₀ (e s)))
  (h₆ : t ≠ s)
  (h₇ : h₃.IsReduced h₄)
  (h₈ : h₃.length (h₃.wordProd h₄ * h₃.simple t) > h₃.length (h₃.wordProd h₄))
  (h₉ : h₃.length (h₃.wordProd h₄ * h₃.simple s) < h₃.length (h₃.wordProd h₄))
  (w : h₃.length (h₃.wordProd (h₄ ++ [t]) * h₃.simple s) > h₃.length (h₃.wordProd (h₄ ++ [t])))
  (z : h₄.length < n) :
-- imply
  IsPositive (wordSigma M (h₄ ++ [t]) (e s)) := by
-- proof
  apply CoxeterGroup.pos_of_ascent_case_b M h₃ n h₅ h₄ s t h₆ h₇ h₈ h₉ w z

/--
[pos_of_ascent_proof](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/PosOfAscentProof.lean)
-/
@[path]
private lemma pos_of_ascent_proof_eq
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {h₃ : CoxeterSystem M W} :
-- imply
  ∀ (n : ℕ) (h₀ : List B) (s : B), h₀.length = n → h₃.IsReduced h₀ → h₃.length (h₃.wordProd h₀ * h₃.simple s) > h₃.length (h₃.wordProd h₀) → IsPositive (wordSigma M h₀ (e s)) := by
-- proof
  apply CoxeterGroup.pos_of_ascent_proof M h₃

/--
[pos_of_ascent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/PosOfAscentProof.lean)
-/
@[path]
private lemma pos_of_ascent_eq
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {h₃ : CoxeterSystem M W}
  {h₀ : List B}
  {s : B}
-- given
  (y : h₃.IsReduced h₀)
  (w : h₃.length (h₃.wordProd h₀ * h₃.simple s) > h₃.length (h₃.wordProd h₀)) :
-- imply
  IsPositive (wordSigma M h₀ (e s)) := by
-- proof
  apply CoxeterGroup.pos_of_ascent M h₃ h₀ s y w

/--
[neg_of_descent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/PosOfAscentProof.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {h₃ : CoxeterSystem M W}
  {h₀ : List B}
  {s : B}
-- given
  (y : h₃.IsReduced h₀)
  (p : h₃.length (h₃.wordProd h₀ * h₃.simple s) < h₃.length (h₃.wordProd h₀)) :
-- imply
  IsNegative (wordSigma M h₀ (e s)) := by
-- proof
  apply CoxeterGroup.neg_of_descent M h₃ h₀ s y p


-- created on 2026-10-23
-- updated on 2026-12-31
