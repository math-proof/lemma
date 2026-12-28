/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PadicElliptic.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.PadicElliptic
@[expose] public section
noncomputable section
open scoped Padic
attribute [local instance] Classical.dec
namespace PadicElliptic
variable {p : ℕ} [Fact p.Prime]

/-- The $n$-th piece $E_n(\mathbb{Q}_p)$ of the $p$-adic filtration on $E(\mathbb{Q}_p)$ realized
as an additive subgroup, with closure properties supplied by `negation_preserves_filtration` and
`addition_preserves_filtration`. -/
def padicFiltration (W : WeierstrassCurve ℚ)
    (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (n : ℕ) :
    AddSubgroup (PadicPointGroup W (p := p)) where
  carrier := {P | InPadicFiltration W n P}
  zero_mem' := trivial
  add_mem' {a b} ha hb := addition_preserves_filtration W ha1 ha2 ha3 n a b ha hb
  neg_mem' {a} ha := negation_preserves_filtration ha1 ha3 a ha

end PadicElliptic
end
