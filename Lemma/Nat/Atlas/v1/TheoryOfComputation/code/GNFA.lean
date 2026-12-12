module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.TheoryOfComputation.code.GNFA
open List Set Sipser Sipser.GNFA


/--
[mem_language](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/GNFA.lean)
-/
@[path]
private lemma main
  [Fintype Q]
  {G : GNFA Q σ}
  {w : List σ} :
-- imply
  w ∈ G.language ↔ G.accepts w := by
-- proof
  apply Sipser.GNFA.mem_language

/--
[AcceptPath.trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/GNFA.lean)
-/
@[path]
private lemma acceptPath_trans
  [Fintype Q]
  {G : GNFA Q σ}
-- given
  (h₀ : AcceptPath G q₁ q₂ w₁)
  (h₁ : AcceptPath G q₂ q₃ w₂) :
-- imply
  AcceptPath G q₁ q₃ (w₁ ++ w₂) :=
-- proof
  (h₁.rec
    (motive := fun {qmid w} _ =>
      ∀ {q₁ w₁}, AcceptPath G q₁ q₂ w₁ → AcceptPath G q₁ qmid (w₁ ++ w))
    (fun {q₁ w₁} h₀ => by simpa using h₀)
    (fun {qmid q'} {wa wb} path hmatch ih {q₁ w₁} h₀ => by simpa only [List.append_assoc] using AcceptPath.cons (ih h₀) hmatch)) h₀

/--
[accepts_of_single_transition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/GNFA.lean)
-/
@[path]
private lemma accepts_of_single_transition
  [Fintype Q]
  {G : GNFA Q σ}
  {w : List σ}
-- given
  (h : w ∈ (G.δ G.start G.accept).matches') :
-- imply
  G.accepts w := by
-- proof
  show AcceptPath G G.start G.accept w
  have : AcceptPath G G.start G.accept ([] ++ w) :=
    AcceptPath.cons (AcceptPath.nil G.start) h
  simpa using this


-- created on 2026-10-23
-- updated on 2026-12-12
