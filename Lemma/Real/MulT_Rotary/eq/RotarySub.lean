import Lemma.Fin.Any_In_BraceCastAdd__NatAdd
import Lemma.Fin.CastAdd.ne.NatAdd
import Lemma.Fin.InjectiveNatAdd
import Lemma.Real.Sum.eq.Add_Sum
import Lemma.Real.MulT_RotaryOn.eq.RotaryOnSub.All_Eq_AddSumS_Get_Get.All_OrAnyS_EqGet.All_NeGetS.Injective.Injective
import Def.FunctionFin_Real.Matrix_Fin_Real
open Fin Matrix Real
open scoped Matrix Real


private lemma surj
  {d : ℕ} :
-- imply
  ∀ i : Fin (d + d), (∃ t, Fin.castAdd d t = i) ∨ ∃ t, Fin.natAdd d t = i := by
-- proof
  intro i
  obtain ⟨t, ht⟩ := Any_In_BraceCastAdd__NatAdd i
  obtain (h1 | h2) : (Fin.castAdd d t = i) ∨ (Fin.natAdd d t = i) := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm] using ht
  ·
    exact Or.inl ⟨t, h1⟩
  ·
    exact Or.inr ⟨t, h2⟩

/-- Left-transposing a half-plane rotation multiplies the angles:
`(R α)ᵀ * R β = R (β - α)`. See also the interleaved counterpart
`Real.MulT_Rotary'.eq.Rotary'Sub`. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ) :
-- imply
  (α.rotary)ᵀ * β.rotary = (β - α).rotary := by
-- proof
  simpa [Function.rotary] using
    MulT_RotaryOn.eq.RotaryOnSub.All_Eq_AddSumS_Get_Get.All_OrAnyS_EqGet.All_NeGetS.Injective.Injective
      (Fin.castAdd_injective d d) (InjectiveNatAdd d) CastAdd.ne.NatAdd surj (Sum.eq.Add_Sum (d := d)) α β


-- created on 2026-11-28
-- updated on 2026-12-11
