/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section25.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section25.Part3

@[expose] public section
open CategoryTheory
noncomputable section
namespace KunnethTopological

/-- The Künneth tensor map (cross product on homology with $R$ coefficients):
$\bigoplus_{p+q=n} H_p(X; R) \otimes H_q(Y; R) \to H_n(X \times Y; R)$, obtained as the
composite of the algebraic Künneth map and the Eilenberg–Zilber isomorphism. -/
noncomputable def kunnethMap
    (R : Type) [CommRing R] [IsPrincipalIdealRing R]
    (n : ℕ) (X Y : TopCat.{0}) :
    kunnethTensorTerm R n X Y ⟶ singularHomologyMod R n (TopCat.of (↥X × ↥Y)) := by sorry

/-- The Künneth boundary map: $H_n(X \times Y; R) \to \bigoplus_{p+q=n-1}
\mathrm{Tor}_1^R(H_p(X; R), H_q(Y; R))$, obtained from the Eilenberg–Zilber map and the
algebraic Künneth connecting morphism. -/
noncomputable def kunnethBoundary
    (R : Type) [CommRing R] [IsPrincipalIdealRing R]
    (n : ℕ) (X Y : TopCat.{0}) :
    singularHomologyMod R n (TopCat.of (↥X × ↥Y)) ⟶ kunnethTorTerm R n X Y := by sorry

/-- The Künneth short complex of $R$-modules:
$\bigoplus_{p+q=n} H_p(X) \otimes H_q(Y) \to H_n(X \times Y) \to
\bigoplus_{p+q=n-1} \mathrm{Tor}_1(H_p(X), H_q(Y))$. -/
def kunnethShortExact
    (R : Type) [CommRing R] [IsPrincipalIdealRing R]
    (n : ℕ) (X Y : TopCat.{0}) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk (kunnethMap R n X Y) (kunnethBoundary R n X Y) (by sorry)

end KunnethTopological
end
