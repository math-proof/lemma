module
public import Structure.v1.Atlas.ArithmeticGeometry.code.FaltingsTheorem
@[expose] public section


def IrreducibleCurveOverQ.ratPoints (C : IrreducibleCurveOverQ) : Type :=
  projectiveRatPoints C.n C.definingEquations
