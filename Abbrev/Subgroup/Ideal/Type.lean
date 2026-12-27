module
public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
@[expose] public section


abbrev inertiaGroup {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B]
    (Q : Ideal B) : Subgroup G :=
  Q.inertia G

open scoped Pointwise in
abbrev decompositionGroup {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B]
    (Q : Ideal B) : Subgroup G :=
  MulAction.stabilizer G Q
