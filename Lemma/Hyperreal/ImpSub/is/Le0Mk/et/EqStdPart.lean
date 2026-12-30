module
public import Lemma.Hyperreal.IsSt.is.All_LtAbs
open Hyperreal ArchimedeanClass


/--
attribute generated:
- [path](?lemma=Hyperreal.ImpSub.is.Le0Mk.et.EqStdPart)
- [comm](?lemma=Hyperreal.Le0Mk.et.EqStdPart.is.ImpSub)
- [mp](?lemma=Hyperreal.Le0Mk.et.EqStdPart.of.ImpSub)
- [mpr](?lemma=Hyperreal.ImpSub.of.Le0Mk.et.EqStdPart)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (x : ℝ*)
  (r : ℝ) :
-- imply
  (x - r) → 0 ↔ 0 ≤ ArchimedeanClass.mk x ∧ stdPart x = r := by
-- proof
  rw [IsSt.is.All_LtAbs]
  simp [Int.LtAbsSub.is.LtSub.Lt_Add]
  constructor
  ·
    intro h
    refine ⟨?_, ArchimedeanClass.stdPart_eq Hyperreal.coeRingHom (fun s hs ↦ ?_) (fun s hs ↦ ?_)⟩
    ·
      have h := h 1 zero_lt_one
      exact ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean Hyperreal.coeRingHom h.1.le h.2.le
    ·
      simpa using (h _ (sub_pos_of_lt hs)).1.le
    ·
      simpa using (h _ (sub_pos_of_lt hs)).2.le
  ·
    intro h
    obtain ⟨h, rfl⟩ := h
    refine fun y hy ↦ ⟨?_, ?_⟩
    ·
      apply ArchimedeanClass.lt_of_lt_stdPart Hyperreal.coeRingHom h
      simpa
    ·
      apply ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom h
      simpa


-- Compatibility for callers using IsSt with or without explicit et.
public section
namespace Hyperreal
alias IsSt.is.Le0Mk.et.EqStdPart := ImpSub.is.Le0Mk.et.EqStdPart
alias Le0Mk.et.EqStdPart.is.IsSt := Le0Mk.et.EqStdPart.is.ImpSub
alias Le0Mk.et.EqStdPart.of.IsSt := Le0Mk.et.EqStdPart.of.ImpSub
alias IsSt.of.Le0Mk.et.EqStdPart := ImpSub.of.Le0Mk.et.EqStdPart
alias IsSt.is.Le0Mk.EqStdPart := ImpSub.is.Le0Mk.et.EqStdPart
alias Le0Mk.EqStdPart.is.IsSt := Le0Mk.et.EqStdPart.is.ImpSub
alias Le0Mk.EqStdPart.of.IsSt := Le0Mk.et.EqStdPart.of.ImpSub
alias IsSt.of.Le0Mk.EqStdPart := ImpSub.of.Le0Mk.et.EqStdPart
end Hyperreal
end


-- created on 2026-07-07
-- updated on 2026-12-30
