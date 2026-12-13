module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.ChromaticSymmetric
open SimpleGraph


public abbrev SimpleGraph.SameChromaticSymmetricFunction.refl
  [Finite V]
  {G : SimpleGraph V} :
-- imply
  SameChromaticSymmetricFunction G G :=
-- proof
  fun _ _ => rfl

public abbrev SimpleGraph.SameChromaticSymmetricFunction.symm
  [Finite V] [Finite W]
  {G : SimpleGraph V}
  {H : SimpleGraph W}
-- given
  (h : SameChromaticSymmetricFunction G H) :
-- imply
  SameChromaticSymmetricFunction H G :=
-- proof
  fun k multiplicity => (h k multiplicity).symm

public abbrev SimpleGraph.SameChromaticSymmetricFunction.trans
  [Finite V] [Finite W] [Finite U]
  {G : SimpleGraph V}
  {H : SimpleGraph W}
  {K : SimpleGraph U}
-- given
  (h₀ : SameChromaticSymmetricFunction G H)
  (h₁ : SameChromaticSymmetricFunction H K) :
-- imply
  SameChromaticSymmetricFunction G K :=
-- proof
  fun k multiplicity => (h₀ k multiplicity).trans (h₁ k multiplicity)

public abbrev SimpleGraph.SameChromaticSymmetricFunction.of_iso
  [Finite V] [Finite W]
  {G : SimpleGraph V}
  {H : SimpleGraph W}
-- given
  (e : SimpleGraph.Iso G H) :
-- imply
  SameChromaticSymmetricFunction G H := by
-- proof
  intro k multiplicity
  let F (c : G.Coloring (Fin k)) : H.Coloring (Fin k) := c.comap e.symm.toHom
  let B (d : H.Coloring (Fin k)) : G.Coloring (Fin k) := d.comap e.toHom
  have hfib : ∀ (c : G.Coloring (Fin k)) (color : Fin k),
    Nat.card { w : W // F c w = color } = Nat.card { v : V // c v = color } := by
    intro c color
    apply Nat.card_congr
    refine
      { toFun := fun w => ⟨e.symm w, w.property⟩
        invFun := fun v => ⟨e v, by simpa [F, Coloring.comap] using v.property⟩
        left_inv := fun w => Subtype.ext (by simp)
        right_inv := fun v => Subtype.ext (by simp) }
  let E : Equiv (G.Coloring (Fin k)) (H.Coloring (Fin k)) :=
    { toFun := F
      invFun := B
      left_inv := fun c => by
        ext v
        simp [F, B, Coloring.comap]
      right_inv := fun d => by
        ext w
        simp [F, B, Coloring.comap] }
  apply Nat.card_congr
  refine E.subtypeEquiv (fun c => ?_)
  constructor
  ·
    intro h color
    change Nat.card { w : W // F c w = color } = multiplicity color
    rw [hfib c color]
    exact h color
  ·
    intro h color
    rw [← hfib c color]
    exact h color


/--
[SameChromaticSymmetricFunction.refl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/ChromaticSymmetric.lean)
-/
@[path]
private lemma main
  [Finite V]
  {G : SimpleGraph V} :
-- imply
  SameChromaticSymmetricFunction G G :=
-- proof
  SimpleGraph.SameChromaticSymmetricFunction.refl

/--
[SameChromaticSymmetricFunction.symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/ChromaticSymmetric.lean)
-/
@[path]
private lemma symm_eq
  [Finite V] [Finite W]
  {G : SimpleGraph V}
  {H : SimpleGraph W}
-- given
  (h : SameChromaticSymmetricFunction G H) :
-- imply
  SameChromaticSymmetricFunction H G :=
-- proof
  SimpleGraph.SameChromaticSymmetricFunction.symm h

/--
[SameChromaticSymmetricFunction.trans](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/ChromaticSymmetric.lean)
-/
@[path]
private lemma trans_eq
  [Finite V] [Finite W] [Finite U]
  {G : SimpleGraph V}
  {H : SimpleGraph W}
  {K : SimpleGraph U}
-- given
  (h₀ : SameChromaticSymmetricFunction G H)
  (h₁ : SameChromaticSymmetricFunction H K) :
-- imply
  SameChromaticSymmetricFunction G K :=
-- proof
  SimpleGraph.SameChromaticSymmetricFunction.trans h₀ h₁

/--
[SameChromaticSymmetricFunction.of_iso](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/ChromaticSymmetric.lean)
-/
@[path]
private lemma of_iso
  [Finite V] [Finite W]
  {G : SimpleGraph V}
  {H : SimpleGraph W}
-- given
  (e : SimpleGraph.Iso G H) :
-- imply
  SameChromaticSymmetricFunction G H :=
-- proof
  SimpleGraph.SameChromaticSymmetricFunction.of_iso e


-- created on 2026-10-20
-- updated on 2026-12-13
