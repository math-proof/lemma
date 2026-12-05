module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.CPythonListsort.Code.Policy.PendingLayout
public import Structure.CPythonListsort.Code.Transcription.MergeAt
public import Def.CPythonListsort.Code.Transcription.MergeAt.Part3
public import Theorem.CPythonListsort.Code.Transcription.MergeAt
public import Lemma.List.Atlas.CPythonListsort.Code.Policy.PendingLayout
public import Theorem.List.Atlas.CPythonListsort.Code.Transcription.MergeAt

public section


namespace CPythonListsort

/--
[PendingRunsCover.mergeAdjacent](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Policy/MergeAtPreservation.lean)
-/
@[path]
public lemma PendingRunsCover.mergeAdjacent
  {cursor limit : Nat}
  {before after : List PendingRun}
  {left right : PendingRun}
-- given
  (hcover : PendingRunsCover cursor limit (before ++ left :: right :: after))
  (hfit : left.len.toNat + right.len.toNat < 2 ^ 63) :
-- imply
  PendingRunsCover cursor limit (before ++ ({ left with len := left.len + right.len } : PendingRun) :: after) := by
-- proof
  have hfit64 : left.len.toNat + right.len.toNat < 2 ^ 64 := by
    norm_num at hfit ⊢
    omega
  have hsum :
    (left.len + right.len).toNat =
      left.len.toNat + right.len.toNat :=
    BitVec.toNat_add_of_lt hfit64
  have hnonnegative : (left.len + right.len).Nonnegative := by
    rw [PySSize.Nonnegative, BitVec.msb_eq_false_iff_two_mul_lt, hsum]
    norm_num at hfit ⊢
    omega
  induction before generalizing cursor with
  | nil =>
    simp only [List.nil_append, PendingRunsCover] at hcover ⊢
    rcases hcover with
      ⟨hleftBase, hleftNonnegative, hleftPositive, _, hrightBase,
        _, hrightPositive, hrightEnd, hafter⟩
    have hend :
      ({ left with len := left.len + right.len } : PendingRun).endIndex =
        right.endIndex := by
      simp only [PendingRun.endIndex]
      simp only [hsum]
      rw [hrightBase]
      simp only [PendingRun.endIndex]
      omega
    exact
      ⟨hleftBase, hnonnegative, by simp only [hsum]; omega,
        hend.le.trans hrightEnd, hend.symm ▸ hafter⟩
  | cons run before ih =>
    simp only [List.cons_append, PendingRunsCover] at hcover ⊢
    exact
      ⟨hcover.1, hcover.2.1, hcover.2.2.1, hcover.2.2.2.1,
        ih hcover.2.2.2.2⟩

end CPythonListsort

namespace CPythonListsort

/--
[PendingRunsCover.pair_spec](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Policy/MergeAtPreservation.lean)
-/
@[path]
public lemma PendingRunsCover.pair_spec
  {cursor limit : Nat}
  {before after : List PendingRun}
  {left right : PendingRun}
-- given
  (hcover : PendingRunsCover cursor limit (before ++ left :: right :: after)) :
-- imply
  left.len.Nonnegative ∧ 0 < left.len.toNat ∧ right.len.Nonnegative ∧ 0 < right.len.toNat ∧ left.endIndex = right.base := by
-- proof
  induction before generalizing cursor with
  | nil =>
    simp only [List.nil_append, PendingRunsCover] at hcover
    rcases hcover with
      ⟨_, hleftNonnegative, hleftPositive, _, hrightBase,
        hrightNonnegative, hrightPositive, _, _⟩
    exact
      ⟨hleftNonnegative, hleftPositive, hrightNonnegative,
        hrightPositive, hrightBase.symm⟩
  | cons run before ih =>
    simp only [List.cons_append, PendingRunsCover] at hcover
    exact ih hcover.2.2.2.2

end CPythonListsort

namespace CPythonListsort

/--
[PendingLayout.pairFits](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Policy/MergeAtPreservation.lean)
-/
@[path]
public lemma PendingLayout.pairFits
  {κ : Type u}
  {ν : Type v}
  {state : MergeState κ ν}
  {scanned : Nat}
  {before after : List PendingRun}
  {left right : PendingRun}
-- given
  (hlayout : PendingLayout state scanned)
  (hsplit : state.pending.toList = before ++ left :: right :: after) :
-- imply
  left.len.toNat + right.len.toNat < 2 ^ 63 := by
-- proof
  obtain ⟨hlistNonnegative, _, hscanned, hcover⟩ := hlayout
  have htotal := hcover.totalLength
  rw [hsplit] at htotal
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at htotal
  have hpairLe : left.len.toNat + right.len.toNat ≤ scanned := by
    omega
  have hlistLt : state.listlen.toNat < 2 ^ 63 := by
    rw [PySSize.Nonnegative, BitVec.msb_eq_false_iff_two_mul_lt] at hlistNonnegative
    norm_num at hlistNonnegative ⊢
    omega
  omega

end CPythonListsort

namespace CPythonListsort

/--
[Array.toList_set_eraseIdx_adjacent](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Policy/MergeAtPreservation.lean)
-/
@[path]
public lemma Array.toList_set_eraseIdx_adjacent
  {α : Type u}
  {xs : Array α}
  {i : Nat}
  {before after : List α}
  {left right replacement : α}
-- given
  (hsplit : xs.toList = before ++ left :: right :: after)
  (hbefore : before.length = i) :
-- imply
  ((xs.setIfInBounds i replacement).eraseIdxIfInBounds (i + 1)).toList = before ++ replacement :: after := by
-- proof
  rw [Array.toList_eraseIdxIfInBounds, Array.toList_setIfInBounds]
  rw [hsplit]
  subst i
  rw [List.set_append_right before.length replacement (by omega)]
  simp only [Nat.sub_self, List.set_cons_zero]
  rw [List.eraseIdx_append_of_length_le (by omega)]
  simp

end CPythonListsort

namespace CPythonListsort

variable {κ : Type u} {ν : Type v}
/--
[pendingLayout_after_mergeAdjacent](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Policy/MergeAtPreservation.lean)
transport `PendingLayout`; merge data and comparator behavior are irrelevant.
-/
@[path]
private theorem pendingLayout_after_mergeAdjacent
  (state state' : MergeState κ ν) (scanned : Nat)
  (before after : List PendingRun) (left right : PendingRun)
  (hlayout : PendingLayout state scanned)
  (hsplit :
    state.pending.toList = before ++ left :: right :: after)
  (hlistlen : state'.listlen = state.listlen)
  (hbasekeys : state'.basekeys = state.basekeys)
  (hdataSize : state'.data.entries.size = state.data.entries.size)
  (hpending :
    state'.pending.toList =
      before ++
        ({ left with len := left.len + right.len } : PendingRun) :: after) :
  PendingLayout state' scanned := by
  obtain ⟨hlistNonnegative, hdataBound, hscanned, hcover⟩ := hlayout
  have hfit : left.len.toNat + right.len.toNat < 2 ^ 63 :=
    PendingLayout.pairFits
      ⟨hlistNonnegative, hdataBound, hscanned, hcover⟩ hsplit
  rw [hsplit] at hcover
  have hmerged := hcover.mergeAdjacent hfit
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hlistlen] using hlistNonnegative
  · simpa only [hbasekeys, hlistlen, hdataSize] using hdataBound
  · simpa only [hlistlen] using hscanned
  · simpa only [hbasekeys, hpending] using hmerged

end CPythonListsort

namespace CPythonListsort

/--
[mergeAt_preserves_pendingLayout](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Policy/MergeAtPreservation.lean)
-/
@[path]
public lemma mergeAt_preserves_pendingLayout
  {κ : Type u}
  {ν : Type v}
  {state : MergeState κ ν}
  {scanned i : Nat}
  {result : MergeAtResult κ ν}
-- given
  (hlayout : PendingLayout state scanned)
  (hmerge : mergeAt? state i = some result) :
-- imply
  ∃ before left right after, before.length = i ∧ state.pending.toList = before ++ left :: right :: after ∧ result.state.pending.toList = before ++ ({ left with len := left.len + right.len } : PendingRun) :: after ∧ left.len.Nonnegative ∧ 0 < left.len.toNat ∧ right.len.Nonnegative ∧ 0 < right.len.toNat ∧ left.endIndex = right.base ∧ (left.len + right.len).toNat = left.len.toNat + right.len.toNat ∧ PendingLayout result.state scanned := by
-- proof
  rcases mergeAt_pending_frame_of_eq_some hmerge with
    ⟨left, right, hleft, hright, hlistlen, hbasekeys, hdataSize, hpending⟩
  rcases List.Atlas.CPythonListsort.Code.Policy.PendingLayout.pair_split_aux hleft hright with
    ⟨before, after, hbefore, hsplit⟩
  have hresultPending :
    result.state.pending.toList =
      before ++
        ({ left with len := left.len + right.len } : PendingRun) :: after := by
    calc
      result.state.pending.toList =
        ((state.pending.setIfInBounds i
          ({ left with len := left.len + right.len } : PendingRun))
          |>.eraseIdxIfInBounds (i + 1)).toList :=
        congrArg Array.toList hpending
      _ = before ++
        ({ left with len := left.len + right.len } : PendingRun) :: after :=
        Array.toList_set_eraseIdx_adjacent hsplit hbefore
  have hcover := hlayout.2.2.2
  rw [hsplit] at hcover
  rcases hcover.pair_spec with
    ⟨hleftNonnegative, hleftPositive, hrightNonnegative, hrightPositive,
      hadjacent⟩
  have hfit : left.len.toNat + right.len.toNat < 2 ^ 63 :=
    hlayout.pairFits hsplit
  have hfit64 : left.len.toNat + right.len.toNat < 2 ^ 64 := by
    norm_num at hfit ⊢
    omega
  have hsum :
    (left.len + right.len).toNat =
      left.len.toNat + right.len.toNat :=
    BitVec.toNat_add_of_lt hfit64
  refine
    ⟨before, left, right, after, hbefore, hsplit, hresultPending,
      hleftNonnegative, hleftPositive, hrightNonnegative, hrightPositive,
      hadjacent, hsum, ?_⟩
  exact pendingLayout_after_mergeAdjacent state result.state scanned
    before after left right hlayout hsplit hlistlen hbasekeys hdataSize
    hresultPending

end CPythonListsort


-- created on 2026-10-23
