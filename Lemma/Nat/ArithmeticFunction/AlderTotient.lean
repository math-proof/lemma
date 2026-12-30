module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.ArithmeticFunction.AlderTotient
open ArithmeticFunction
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[alderTotientTwo_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
@[path]
private lemma main
  (k : ℕ) :
-- imply
  alderTotientTwo k =
      ((Finset.range k).filter fun r =>
        Nat.Coprime k r ∧ Nat.Coprime k (2 * r + 1)).card :=
-- proof
  rfl


/--
[alderTotientTwo_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
public abbrev ArithmeticFunction.alderTotientTwo_apply := @_root_.main



/--
[alderTotientTwo_succ_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
@[path]
private lemma alderTotientTwo_succ_apply_path
  {k : ℕ} :
-- imply
  alderTotientTwo (k + 1) =
      ((Finset.range (k + 1)).filter fun r =>
        Nat.Coprime r (k + 1) ∧ Nat.Coprime (2 * r + 1) (k + 1)).card := by
-- proof
  have h := main (k + 1)
  have heq :
    ((Finset.range (k + 1)).filter fun r =>
      Nat.Coprime (k + 1) r ∧ Nat.Coprime (k + 1) (2 * r + 1)) =
      ((Finset.range (k + 1)).filter fun r =>
        Nat.Coprime r (k + 1) ∧ Nat.Coprime (2 * r + 1) (k + 1)) := by
    apply Finset.filter_congr
    intro r _
    exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.coprime_comm.mp h1, Nat.coprime_comm.mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨Nat.coprime_comm.mpr h1, Nat.coprime_comm.mpr h2⟩⟩
  rw [h, heq]


/--
[alderTotientTwo_succ_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
public abbrev ArithmeticFunction.alderTotientTwo_succ_apply := @_root_.alderTotientTwo_succ_apply_path



/--
[alderTotientTwo_succ_Iic_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
@[path]
private lemma alderTotientTwo_succ_Iic_apply_path
  {k : ℕ} :
-- imply
  alderTotientTwo (k + 1) =
      ((Finset.Iic k).filter fun r =>
        Nat.Coprime r (k + 1) ∧ Nat.Coprime (2 * r + 1) (k + 1)).card := by
-- proof
  rw [alderTotientTwo_succ_apply_path]
  congr 1
  ext r
  simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Iic]


/--
[alderTotientTwo_succ_Iic_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
public abbrev ArithmeticFunction.alderTotientTwo_succ_Iic_apply := @_root_.alderTotientTwo_succ_Iic_apply_path



/--
[alderTotientTwo_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
@[path]
private lemma alderTotientTwo_zero_path
  :
-- imply
  alderTotientTwo 0 = 0 :=
-- proof
  rfl


/--
[alderTotientTwo_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
public abbrev ArithmeticFunction.alderTotientTwo_zero := @_root_.alderTotientTwo_zero_path



/--
[alderTotientTwo_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
@[path]
private lemma alderTotientTwo_one_path
  :
-- imply
  alderTotientTwo 1 = 1 :=
-- proof
  rfl


/--
[alderTotientTwo_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
public abbrev ArithmeticFunction.alderTotientTwo_one := @_root_.alderTotientTwo_one_path



/--
[alderTotientTwo_le_totient](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/AlderTotient.lean)
-/
@[path]
private lemma alderTotientTwo_le_totient_path
  {k : ℕ} :
-- imply
  alderTotientTwo k ≤ Nat.totient k := by
-- proof
  rw [main, Nat.totient_eq_card_coprime k]
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  obtain ⟨hmem, h1, _⟩ := hr
  exact ⟨hmem, h1⟩


-- created on 2026-10-20
-- updated on 2026-12-30