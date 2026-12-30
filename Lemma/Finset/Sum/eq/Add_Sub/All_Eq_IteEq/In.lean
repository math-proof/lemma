import Lemma.Finset.Sum.All_Eq
import Lemma.Int.SubAdd.eq.Add_Sub
import Lemma.Int.AddSub.eq.SubAdd
import Lemma.Nat.Add.is.Eq
import Lemma.Finset.Filter_Eq.eq.Brace.In
open Set Nat Finset Int


@[path]
private lemma main
  [DecidableEq ι]
  [AddCommGroup α]
  {i' : ι}
  {x y y' : ι → α}
  {s : Finset ι}
-- given
  (h₀ : i' ∈ s)
  (h₁ : ∀ i ∈ s, y' i = if i = i' then x i else y i) :
-- imply
  ∑ i ∈ s, y' i = (∑ i ∈ s, y i) + (x i' - y i') := by
-- proof
  have := Sum.All_Eq h₁
  rw [Finset.sum_ite] at this
  simp [Filter_Eq.eq.Brace.In h₀] at this
  rw [this]
  rw [Add.comm]
  rw [Add_Sub.eq.SubAdd]
  rw [SubAdd.eq.AddSub]
  apply Add.of.Eq (x i')
  rw [Finset.sum_filter]
  let y'' := fun i => if i = i' then y i else y i
  have h₂ : ∀ i ∈ s, y'' i = if i = i' then y i else y i := by
    intro i hi
    if h : i = i' then
      rw [h]
    else
      unfold y''
      simp [h]
  have h₃ : ∀ i ∈ s, y'' i = (y i) := by
    simp at h₂
    intro i hi
    apply h₂ i hi
  have h₃ := Sum.All_Eq h₃
  have := Sum.All_Eq h₂
  have := h₃.symm.trans this
  rw [Finset.sum_ite] at this
  rw [this]
  repeat rw [Finset.sum_filter]
  simp [h₀]


-- created on 2025-04-06
-- updated on 2026-12-30
