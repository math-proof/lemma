module

public import Mathlib
public import Structure.ModularCurve.LevelPData.Type.Type.Type.Type

@[expose] public section

open ModularCurve


def ModularCurve.LevelPData.map {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    (f : A →+* B) (D : LevelPData A) : LevelPData B :=
  ⟨f D.xP, f D.yP, f D.xQ, f D.yQ⟩
