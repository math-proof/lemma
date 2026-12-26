module
public import Mathlib
public import Theorem.Combinatorics.Enumerative.Partition.NPartition.Part4
public import Instance.AddCommMonoid.NPartition
public import Instance.CoeFun.NPartition.Fun_FunctionFin_Nat
public import Instance.LE.NPartition
public import Instance.Preorder.NPartition
public import Instance.PartialOrder.NPartition

@[expose] public section

open Finset BigOperators

variable {N : ℕ}

namespace NPartition

variable {N : ℕ}

/-- The set of N-partitions with entries bounded by M is finite.
    This is useful for cardinality arguments in symmetric function theory. -/
noncomputable instance instFintypeBounded (M : ℕ) :
    Fintype { μ : NPartition N // ∀ i, μ.parts i ≤ M } := by
  -- Strategy: embed into Fin N → Fin (M + 1) which is finite
  let S := { f : Fin N → Fin (M + 1) // Antitone f }
  have hS : Fintype S := Subtype.fintype _
  let φ : { μ : NPartition N // ∀ i, μ.parts i ≤ M } → S := fun ⟨μ, hμ⟩ =>
    ⟨fun i => ⟨μ.parts i, Nat.lt_succ_of_le (hμ i)⟩, fun i j hij =>
      Fin.mk_le_mk.mpr (μ.antitone hij)⟩
  have hφ : Function.Injective φ := by
    intro ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩ heq
    apply Subtype.ext
    apply ext
    funext i
    exact Fin.val_eq_of_eq (congr_fun (congr_arg Subtype.val heq) i)
  exact Fintype.ofInjective φ hφ

/-- The set of N-partitions with size bounded by n is finite.
    This follows from the fact that if size ≤ n, then all entries are ≤ n.
    This is needed for counting SSYT of bounded content. -/
noncomputable instance instFintypeSizeBounded (n : ℕ) :
    Fintype { μ : NPartition N // μ.size ≤ n } := by
  -- If size ≤ n, then all entries are ≤ n (since each entry ≤ size)
  -- So we can embed into the bounded-entry type
  let T := { μ : NPartition N // ∀ i, μ.parts i ≤ n }
  have hT : Fintype T := instFintypeBounded n
  let φ : { μ : NPartition N // μ.size ≤ n } → T := fun ⟨μ, hμ⟩ =>
    ⟨μ, fun i => le_trans (parts_le_size μ i) hμ⟩
  have hφ : Function.Injective φ := by
    intro a b heq
    apply Subtype.ext
    simpa [φ] using congrArg (Subtype.val : T → NPartition N) heq
  exact Fintype.ofInjective φ hφ

/-- The set of N-partitions with exact size n is finite.
    This is a subtype of the bounded-size type. -/
noncomputable instance instFintypeSizeEq (n : ℕ) :
    Fintype { μ : NPartition N // μ.size = n } := by
  have hBounded : Fintype { μ : NPartition N // μ.size ≤ n } := instFintypeSizeBounded n
  let φ : { μ : NPartition N // μ.size = n } → { μ : NPartition N // μ.size ≤ n } :=
    fun ⟨μ, hμ⟩ => ⟨μ, le_of_eq hμ⟩
  have hφ : Function.Injective φ := by
    intro ⟨μ₁, _⟩ ⟨μ₂, _⟩ heq
    apply Subtype.ext
    simpa [φ] using heq
  exact Fintype.ofInjective φ hφ

end NPartition
