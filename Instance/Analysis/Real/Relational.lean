module

public import Lemma.Rat.Div.eq.One.of.Ne_0
public import Lemma.Rat.InvDiv.eq.Div
public import Lemma.Rat.MulDivS.eq.Div.of.Ne_0
public import Lemma.Hyperreal.EqStdPart
public import Lemma.Hyperreal.InfinitesimalSub.EqStdPart.NotInfinite
public import Lemma.Hyperreal.EqStdPart_0
public import Lemma.Hyperreal.StdPartInv.eq.Inv.EqStdPart
public import Lemma.Hyperreal.Infinitesimal0
public import Lemma.Hyperreal.Function_0
public import Lemma.Nat.NotLt.is.Ge
public import Abbrev.Analysis.Real.Relational
import Lemma.Hyperreal.NotInfinite.NeStdPart_0
import Lemma.Hyperreal.NotImpSubDiv.NotImp_0
@[expose] public section

open Hyperreal Rat Nat Int


/--
the approx operator that defines asymptotically equivalence/closeness between hyperreal numbers.
numerical analogy:
- [math.isclose][https://docs.python.org/3/library/math.html#math.isclose]
- [numpy.isclose][https://numpy.org/doc/stable/reference/generated/numpy.isclose.html]
-/
instance : XEq ℝ* where
  r a b := (a → 0) ∧ b → 0 ∨ (a / b - 1) → 0 ∧ ¬b → 0
  iseqv :=
    { refl x := by
        simp
        if h : x → 0 then
          simp [h]
        else
          simp [h]
          rw [Div.eq.One.of.Ne_0]
          .
            simp
            aesop
          .
            contrapose! h
            subst h
            apply Infinitesimal0
      symm {a b} h := by
        if h_a : a → 0 then
          simp [h_a] at ⊢ h
          if h_b : b → 0 then
            simp [h_b]
          else
            obtain h | h := h
            ·
              assumption
            ·
              have := NotImpSubDiv.NotImp_0 h_a h_b (d := 1)
              aesop
        else
          simp [h_a] at ⊢ h
          if h_b : b → 0 then
            grind
          else
            have h := EqStdPart h.left
            have h := StdPartInv.eq.Inv.EqStdPart h
            rw [InvDiv.eq.Div] at h
            simp at h
            apply InfinitesimalSub.EqStdPart.NotInfinite _ h
            apply NotInfinite.NeStdPart_0
            linarith
      trans {a b c} h_ab h_bc:= by
        if h_a : a → 0 then
          simp [h_a] at ⊢ h_ab
          if h_b : b → 0 then
            simp [h_b] at ⊢ h_ab h_bc
            if h_c : c → 0 then
              simp [h_c]
            else
              have := NotImpSubDiv.NotImp_0 h_b h_c (d := 1)
              aesop
          else
            have := NotImpSubDiv.NotImp_0 h_a h_b (d := 1)
            aesop
        else
          simp [h_a] at ⊢ h_ab
          if h_b : b → 0 then
            grind
          else
            simp [h_b] at ⊢ h_ab h_bc
            if h_c : c → 0 then
              grind
            else
              have h_ab := EqStdPart h_ab.left
              have h_bc := EqStdPart h_bc.left
              have h_abc := ArchimedeanClass.stdPart_mul
                (x := a / b)
                (y := b / c)
                (Ge.of.NotLt (NotInfinite.NeStdPart_0 (by linarith)))
                (Ge.of.NotLt (NotInfinite.NeStdPart_0 (by linarith)))
              rw [MulDivS.eq.Div.of.Ne_0] at h_abc
              .
                constructor
                .
                  apply InfinitesimalSub.EqStdPart.NotInfinite
                  .
                    apply NotInfinite.NeStdPart_0
                    simp_all
                  .
                    simp_all
                .
                  grind
              .
                contrapose! h_b
                subst h_b
                apply Infinitesimal0
    }

noncomputable instance : Coe ℝ ℝ* := ⟨Hyperreal.ofReal⟩

