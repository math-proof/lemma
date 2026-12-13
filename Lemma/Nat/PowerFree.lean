module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.PowerFree


public abbrev Nat.isPowerFree_iff
  {n k : ℕ} :
-- imply
  n.IsPowerFree k ↔ k ≥ 2 ∧ n > 0 ∧ ∀ p : ℕ, p.Prime → ¬p ^ k ∣ n :=
-- proof
  Iff.rfl

public abbrev Nat.IsPowerFree.two_le
  {n k : ℕ}
-- given
  (h : n.IsPowerFree k) :
-- imply
  k ≥ 2 :=
-- proof
  h.1

public abbrev Nat.IsPowerFree.pos
  {n k : ℕ}
-- given
  (h : n.IsPowerFree k) :
-- imply
  n > 0 :=
-- proof
  h.2.1

public abbrev Nat.IsPowerFree.not_dvd
  {n k p : ℕ}
-- given
  (h : n.IsPowerFree k)
  (hp : p.Prime) :
-- imply
  ¬p ^ k ∣ n :=
-- proof
  h.2.2 p hp

public abbrev Nat.IsPowerFree.of_dvd
  {m n k : ℕ}
-- given
  (h : n.IsPowerFree k)
  (hmn : m ∣ n) :
-- imply
  m.IsPowerFree k :=
-- proof
  ⟨h.two_le, Nat.pos_of_dvd_of_pos hmn h.pos,
    fun _ hp hdiv => h.not_dvd hp (hdiv.trans hmn)⟩

public abbrev Nat.IsPowerFree.mono
  {n k l : ℕ}
-- given
  (h : n.IsPowerFree k)
  (hkl : k ≤ l) :
-- imply
  n.IsPowerFree l := by
-- proof
  refine ⟨le_trans h.two_le hkl, h.pos, fun p hp hdiv => ?_⟩
  apply h.not_dvd hp
  apply dvd_trans _ hdiv
  obtain ⟨d, rfl⟩ := Nat.le.dest hkl
  rw [pow_add]
  exact dvd_mul_right _ _

public abbrev Nat.isPowerFree_two
  {n : ℕ} :
-- imply
  n.IsPowerFree 2 ↔ Squarefree n := by
-- proof
  constructor
  ·
    intro h
    rw [squarefree_iff_prime_squarefree]
    intro x hx hdiv
    exact h.not_dvd hx (by rwa [pow_two])
  ·
    intro h
    refine ⟨le_refl 2, Nat.pos_of_ne_zero h.ne_zero, fun p hp hdiv => ?_⟩
    rw [squarefree_iff_prime_squarefree] at h
    exact h p hp (by rwa [← pow_two])


/--
[isPowerFree_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PowerFree.lean)
-/
@[path]
private lemma main
  {n k : ℕ} :
-- imply
  n.IsPowerFree k ↔ k ≥ 2 ∧ n > 0 ∧ ∀ p : ℕ, p.Prime → ¬p ^ k ∣ n :=
-- proof
  Nat.isPowerFree_iff

/--
[IsPowerFree.two_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PowerFree.lean)
-/
@[path]
private lemma two_le
  {n k : ℕ}
-- given
  (h : n.IsPowerFree k) :
-- imply
  k ≥ 2 :=
-- proof
  Nat.IsPowerFree.two_le h

/--
[IsPowerFree.pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PowerFree.lean)
-/
@[path]
private lemma pos
  {n k : ℕ}
-- given
  (h : n.IsPowerFree k) :
-- imply
  n > 0 :=
-- proof
  Nat.IsPowerFree.pos h

/--
[IsPowerFree.not_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PowerFree.lean)
-/
@[path]
private lemma not_dvd
  {n k p : ℕ}
-- given
  (h : n.IsPowerFree k)
  (h' : p.Prime) :
-- imply
  ¬p ^ k ∣ n :=
-- proof
  Nat.IsPowerFree.not_dvd h h'

/--
[IsPowerFree.of_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PowerFree.lean)
-/
@[path]
private lemma of_dvd
  {m n k : ℕ}
-- given
  (h : n.IsPowerFree k)
  (hmn : m ∣ n) :
-- imply
  m.IsPowerFree k :=
-- proof
  Nat.IsPowerFree.of_dvd h hmn

/--
[IsPowerFree.mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PowerFree.lean)
-/
@[path]
private lemma mono
  {n k l : ℕ}
-- given
  (h : n.IsPowerFree k)
  (hkl : k ≤ l) :
-- imply
  n.IsPowerFree l :=
-- proof
  Nat.IsPowerFree.mono h hkl

/--
[isPowerFree_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PowerFree.lean)
-/
@[path]
private lemma isPowerFree_two
  {n : ℕ} :
-- imply
  n.IsPowerFree 2 ↔ Squarefree n :=
-- proof
  Nat.isPowerFree_two


-- created on 2026-10-20
-- updated on 2026-12-13
