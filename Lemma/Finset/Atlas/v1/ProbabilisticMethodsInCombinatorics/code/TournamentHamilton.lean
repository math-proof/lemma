module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.TournamentHamilton.Part2
open TournamentHamilton


/--
[card_filter_two_constraints](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/TournamentHamilton.lean)
-/
@[path]
private lemma card_filter_two_constraints_aux
  {n : ℕ}
  {a b : Fin n}
-- given
  (hab : a ≠ b) :
-- imply
  (Finset.univ.filter (fun f : Fin n → Bool => f[a] = true ∧ f[b] = false)).card = 2 ^ (n - 2) := by
-- proof
  classical
  have h1 : (Finset.univ.filter (fun f : Fin n → Bool => f[a] = true ∧ f[b] = false)).card =
    Fintype.card {f : Fin n → Bool // f[a] = true ∧ f[b] = false} := by
    rw [Fintype.card_subtype]
  rw [h1]
  have h2 : Fintype.card {f : Fin n → Bool // f[a] = true ∧ f[b] = false} =
    Fintype.card ({i : Fin n // i ≠ a ∧ i ≠ b} → Bool) := by
    apply Fintype.card_of_bijective
    show Function.Bijective (fun p : {f : Fin n → Bool // f[a] = true ∧ f[b] = false} =>
      fun i : {i : Fin n // i ≠ a ∧ i ≠ b} => p.val (i : Fin n))
    constructor
    ·
      intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h
      change f₁ a = true ∧ f₁ b = false at hf₁
      change f₂ a = true ∧ f₂ b = false at hf₂
      simp only [Subtype.mk.injEq]
      ext i
      if hia : i = a then
        subst hia
        rw [hf₁.1, hf₂.1]
      else if hib : i = b then
        subst hib
        rw [hf₁.2, hf₂.2]
      else
        have := congr_fun h ⟨i, hia, hib⟩
        simpa using this
    ·
      intro g
      refine ⟨⟨fun i => if h : i = a then true else if h2 : i = b then false else g ⟨i, h, h2⟩,
        ?_, ?_⟩, ?_⟩
      · simp
      · simp [hab.symm]
      ·
        ext ⟨i, hi⟩
        simp [hi.1, hi.2]
  rw [h2, Fintype.card_fun, Fintype.card_bool]
  congr 1
  rw [Fintype.card_subtype]
  have h_eq : (Finset.univ.filter (fun i : Fin n => i ≠ a ∧ i ≠ b)) =
    ((Finset.univ : Finset (Fin n)).erase a).erase b := by
    ext x; simp [Finset.mem_erase, ne_eq]; tauto
  rw [h_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/--
[card_good_orientations](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/TournamentHamilton.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {σ : Equiv.Perm (Fin n)}
-- given
  (hn : n ≥ 2) :
-- imply
  (Finset.univ.filter (fun f : Fin n → Bool => f[σ ⟨0, by omega⟩] = true ∧ f[σ ⟨n - 1, by omega⟩] = false)).card = 2 ^ (n - 2) := by
-- proof
  apply card_filter_two_constraints_aux
  exact σ.injective.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)


-- created on 2026-10-23
-- updated on 2026-12-05
