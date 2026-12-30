module
import all Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion.Part11
import all Theorem.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion.Part9
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Def.NumberTheory.QuadraticForms.ThreeSquares
public import Theorem.Nat.QuadraticForms.ThreeSquares
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.FieldTheory.Finite.Basic
public import Instance.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion.Part2
public import Abbrev.MetaMathlibExt.Type.Nat


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticForms/ThreeSquaresLegendreRecursion.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
namespace MetaMathlibExt

def r3leg_incRepImageEquiv {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (w : r3legIso p) :
    {y : r3legRepType (p ^ 2 * n) // r3legInc hp3 w y} ≃
      (r3legImageRep p n (r3legPi hp3 w) : Type) where
  toFun y := ⟨y.1, r3leg_mem_imageRep.mpr
    ⟨r3leg_mem_rep.mp y.1.2, y.2⟩⟩
  invFun y := ⟨⟨y, r3leg_mem_rep.mpr (r3leg_mem_imageRep.mp y.2).1⟩,
    (r3leg_mem_imageRep.mp y.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end MetaMathlibExt
