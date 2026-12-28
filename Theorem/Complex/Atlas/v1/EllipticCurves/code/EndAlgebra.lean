module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.RingInvo
public import Def.v1.Atlas.EllipticCurves.code.TorsionEndomorphism.Part3
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.TorsionEndomorphism
public import Def.v1.Atlas.EllipticCurves.code.EndAlgebra.Part4
public import Instance.AddCommGroup.EndomorphismAlgebra
open RingAntiHom RingInvolution
open scoped TensorProduct


public section

/--
[coe_mk](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndAlgebra.lean)
-/
@[path]
private theorem ringAntiHom_coe_mk
  [Ring R]
  [Ring S]
  {f : R → S}
  (hadd hone hmul) :
-- imply
  ⇑(RingAntiHom.mk f hadd hone hmul) = f :=
-- proof
  rfl

/--
[map_mul_rev'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndAlgebra.lean)
-/
@[path]
private theorem ringInvolution_map_mul_rev'
  [Ring R]
  {φ : RingInvolution R}
  {a b : R} :
-- imply
  φ (a * b) = φ b * φ a :=
-- proof
  φ.toRingAntiHom.map_mul_rev a b

/--
[map_one'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndAlgebra.lean)
-/
@[path]
private theorem ringInvolution_map_one'
  [Ring R]
  {φ : RingInvolution R} :
-- imply
  φ 1 = 1 :=
-- proof
  φ.toRingAntiHom.map_one

/--
[map_add'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndAlgebra.lean)
-/
@[path]
private theorem ringInvolution_map_add'
  [Ring R]
  {φ : RingInvolution R}
  {a b : R} :
-- imply
  φ (a + b) = φ a + φ b :=
-- proof
  φ.toRingAntiHom.map_add a b

/--
[bijective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndAlgebra.lean)
-/
@[path]
private theorem ringInvolution_bijective
  [Ring R]
  {φ : RingInvolution R} :
-- imply
  Function.Bijective φ.toFun :=
-- proof
  ⟨fun a b h => by rw [← φ.involution a, ← φ.involution b, h],
    fun b => ⟨φ b, φ.involution b⟩⟩


-- created on 2026-10-23
