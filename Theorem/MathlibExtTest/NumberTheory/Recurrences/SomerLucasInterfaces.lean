/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/Recurrences/SomerLucasInterfaces.lean -/
module

public import Def.NumberTheory.Recurrences.LucasSequenceFirstKind
public import Lemma.Nat.Recurrences.LucasSequenceFirstKind
public import Theorem.Nat.LucasSequence
public import Def.NumberTheory.Recurrences.NondegenerateLucasPair
public import Def.NumberTheory.LucasSequence

public section

namespace MetaMathlibExt

example {P Q : ℤ} {u : ℕ → ℤ} (h : IsLucasSequenceFirstKind P Q u) : u 0 = 0 :=
  Nat.Recurrences.LucasSequenceFirstKind.initialZero h

example {P Q : ℤ} {u : ℕ → ℤ} (h : IsLucasSequenceFirstKind P Q u) : u 1 = 1 :=
  Nat.Recurrences.LucasSequenceFirstKind.initialOne h

example {P Q : ℤ} {u : ℕ → ℤ} (h : IsLucasSequenceFirstKind P Q u) (n : ℕ) :
    u (n + 2) = P * u (n + 1) - Q * u n :=
  Nat.Recurrences.LucasSequenceFirstKind (n := n) h

example {P Q : ℤ} {u : ℕ → ℤ} (h : IsLucasSequenceFirstKind P Q u) : u 2 = P := by
  have h0 := Nat.Recurrences.LucasSequenceFirstKind.initialZero h
  have h1 := Nat.Recurrences.LucasSequenceFirstKind.initialOne h
  have h2 := Nat.Recurrences.LucasSequenceFirstKind (n := 0) h
  simp only [zero_add] at h2
  rw [h0, h1] at h2
  simpa using h2

example : IsLucasSequenceFirstKind 1 (-1) (lucasU fibonacciLucasParams) := by
  refine ⟨rfl, rfl, fun n => ?_⟩
  simp [lucasU, fibonacciLucasParams]

example {P Q : ℤ} (h : IsNondegenerateLucasPair P Q) : Q ≠ 0 :=
  h.1

example (P : ℤ) : ¬ IsNondegenerateLucasPair P 0 := by
  intro h
  exact h.1 rfl

end MetaMathlibExt
