module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Def.Dynamics.MarkovDecisionProcess.Part5
public import Inductive.Dynamics.MdpHistory


public section

universe u v

/-!
# Histories of a Markov decision process

Ported from MDPLib `MDPLib/MDP/Histories.lean`.

MDPLib fixes an MDP `M` with states `Fin M.S` and actions `Fin M.A` and indexes histories by
it; the history constructions only use the state and action types, so here they are generic
in `S` and `A` (for an `M : MDPSpec S A`, `M.History` is `Hist S A`).

* `Hist S A`: `init s` or `foll h a s` (history `h`, then action `a`, then state `s`).
* `Hist.length` (number of actions), `Hist.last` (last state), `Hist.prefix k`,
  `Hist.isPrefix`.
* `Hist.histories h t`: all histories that follow `h` for `t` decisions;
  `Hist.historiesHorizon S A t`: all histories of length `t`.
* `Hist.OfLength S A t`: histories of length `t`, a `Fintype` via
  `OfLength S A 0 ≃ S` and `OfLength S A (t + 1) ≃ OfLength S A t × A × S`.
  This replaces MDPLib's explicit index maps `MDP.idxToHist` / `MDP.histToIdx` (whose
  inverse laws were left as `sorry`).
-/


namespace Hist

variable {S : Type u} {A : Type v}

-- number of actions taken (MDPLib: `Hist.length`)
@[expose]
def length : Hist S A → ℕ
  | init _ => 0
  | foll h _ _ => h.length + 1

-- the last state (MDPLib: `Hist.last`, `MDP.histToState`)
@[expose]
def last : Hist S A → S
  | init s => s
  | foll _ _ s => s

end Hist

-- the prefix of length k (MDPLib: `Hist.prefix`)
def Hist.prefix {S : Type u} {A : Type v} (k : ℕ) : Hist S A → Hist S A
  | init s => init s
  | foll hp a s => if hp.length + 1 ≤ k then foll hp a s else hp.prefix k

namespace Hist

variable {S : Type u} {A : Type v}

-- whether the first history is a prefix of the second (MDPLib: `isPrefix`)
def isPrefix [DecidableEq S] [DecidableEq A] : Hist S A → Hist S A → Bool
  | init s₁, init s₂ => s₁ = s₂
  | init s₁, foll hp _ _ => isPrefix (init s₁) hp
  | foll _ _ _, init _ => false
  | foll h₁ a₁ s₁, foll h₂ a₂ s₂ =>
    if h₂.length < h₁.length then false
    else if h₁.length < h₂.length then isPrefix (foll h₁ a₁ s₁) h₂
    else a₁ = a₂ ∧ s₁ = s₂ ∧ isPrefix h₁ h₂

-- a state as a history of length 0 (MDPLib: `stateToHistEmbedding`)
@[expose, simps]
def initEmbedding : S ↪ Hist S A := ⟨init, fun _ _ h => init.inj h⟩

-- extending a history by an action and a state (MDPLib: `tupleToHistEmbedding`)
@[expose, simps]
def follEmbedding : Hist S A × A × S ↪ Hist S A :=
  ⟨fun x => foll x.1 x.2.1 x.2.2, fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    obtain ⟨rfl, rfl, rfl⟩ := foll.inj h
    rfl⟩

variable [Fintype S] [Fintype A]

-- all histories that follow h for t decisions (MDPLib: `histories`, `ℋ`)
def histories (h : Hist S A) : ℕ → Finset (Hist S A)
  | 0 => {h}
  | t + 1 => (histories h t ×ˢ Finset.univ ×ˢ Finset.univ).map follEmbedding

-- all histories of length t (MDPLib: `MDP.historiesHorizon`, `ℋₜ`)

variable (S A) in
def historiesHorizon : ℕ → Finset (Hist S A)
  | 0 => Finset.univ.map initEmbedding
  | t + 1 => (historiesHorizon t ×ˢ Finset.univ ×ˢ Finset.univ).map follEmbedding

end Hist
