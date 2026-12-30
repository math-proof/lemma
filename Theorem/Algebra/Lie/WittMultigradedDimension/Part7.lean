module
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Def.Algebra.Lie.FreeLieMultihomogeneousComponent
public import Def.Algebra.Lie.WittMultigradedValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
public import Theorem.Combinatorics.Words.LyndonWord.Part14
public import Theorem.Finset.Words.LyndonWord
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Def.Algebra.Lie.WittMultigradedDimension.Part6
open scoped BigOperators


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/Lie/WittMultigradedDimension.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Witt's multigraded dimension formula

This file proves the multigraded dimension formula for a finitely generated free Lie algebra,
using the Lyndon-word basis and the enumeration of Lyndon words with prescribed content.
-/
namespace MetaMathlibExt

private theorem wittAssocWord_mul (K : Type) [Field K] {r : ℕ}
    (u v : List (Fin r)) :
    wittAssocWord K u * wittAssocWord K v = wittAssocWord K (u ++ v) := by
  rw [show wittAssocWord K u =
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid).symm
      (MonoidAlgebra.single (FreeMonoid.ofList u) 1) by rfl]
  rw [show wittAssocWord K v =
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid).symm
      (MonoidAlgebra.single (FreeMonoid.ofList v) 1) by rfl]
  rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
  rfl

private theorem wittWordSpanGE_le_spanGT_of_lt (K : Type) [Field K] {r : ℕ}
    {u v : List (Fin r)} (hcontent : wittWordContent v = wittWordContent u)
    (hlt : u < v) : wittWordSpanGE K v ≤ wittWordSpanGT K u := by
  apply Submodule.span_mono
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨hz.1.trans hcontent, hlt.trans_le hz.2⟩, rfl⟩

private theorem wittAssocWord_mem_spanGE (K : Type) [Field K] {r : ℕ}
    (w : List (Fin r)) : wittAssocWord K w ∈ wittWordSpanGE K w := by
  apply Submodule.subset_span
  exact ⟨w, ⟨rfl, le_rfl⟩, rfl⟩

private theorem wittWordSpanGT_le_spanGE (K : Type) [Field K] {r : ℕ}
    (w : List (Fin r)) : wittWordSpanGT K w ≤ wittWordSpanGE K w := by
  apply Submodule.span_mono
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨hz.1, hz.2.le⟩, rfl⟩

private theorem wittTriangular_mem_spanGE (K : Type) [Field K] {r : ℕ}
    {w : List (Fin r)} {x : FreeAlgebra K (Fin r)} (hx : WittTriangular K w x) :
    x ∈ wittWordSpanGE K w := by
  rw [← sub_add_cancel x (wittAssocWord K w)]
  exact Submodule.add_mem _ (wittWordSpanGT_le_spanGE K w hx)
    (wittAssocWord_mem_spanGE K w)

theorem wittTriangular_mul (K : Type) [Field K] {r : ℕ}
    {u v : List (Fin r)} {x y : FreeAlgebra K (Fin r)}
    (hx : WittTriangular K u x) (hy : WittTriangular K v y) :
    x * y - wittAssocWord K (u ++ v) ∈ wittWordSpanGT K (u ++ v) := by
  rw [← wittAssocWord_mul]
  have hxy : x * y - wittAssocWord K u * wittAssocWord K v =
      (x - wittAssocWord K u) * y + wittAssocWord K u * (y - wittAssocWord K v) := by
    rw [sub_mul, mul_sub]
    abel
  rw [hxy]
  apply Submodule.add_mem
  · exact wittWordSpanGT_mul_spanGE K hx (wittTriangular_mem_spanGE K hy)
  · exact wittWordSpanGE_mul_spanGT K (wittAssocWord_mem_spanGE K u) hy

theorem wittTriangular_reverse_mul (K : Type) [Field K] {r : ℕ}
    {u v : List (Fin r)} {x y : FreeAlgebra K (Fin r)}
    (hx : WittTriangular K u x) (hy : WittTriangular K v y)
    (hlt : u ++ v < v ++ u) : y * x ∈ wittWordSpanGT K (u ++ v) := by
  have hcontent : wittWordContent (v ++ u) = wittWordContent (u ++ v) := by
    rw [wittWordContent_append, wittWordContent_append]
    funext i
    exact Nat.add_comm _ _
  exact (wittWordSpanGE_le_spanGT_of_lt K hcontent hlt)
    (wittWordSpanGE_mul_spanGE K
      (wittTriangular_mem_spanGE K hy) (wittTriangular_mem_spanGE K hx))

theorem wittLyndon_append_lt_swap {α : Type*} [LinearOrder α]
    {u v : List α} (hu : IsLyndonWord u) (hv : IsLyndonWord v) (huv : u < v) :
    u ++ v < v ++ u := by
  have huvL : WittSuffixLyndon (u ++ v) :=
    wittSuffixLyndon_append ((wittLyndon_iff_suffix u).mp hu)
      ((wittLyndon_iff_suffix v).mp hv) huv
  exact (huvL.2 u v hu.1 hv.1 rfl).trans_le (wittLe_append_self v u)

end MetaMathlibExt
