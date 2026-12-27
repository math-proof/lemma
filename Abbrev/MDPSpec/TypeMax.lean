module
public import Inductive.Dynamics.MdpHistory
@[expose] public section


abbrev MDPSpec.History {S : Type u} {A : Type v} [MeasurableSpace S] [MeasurableSpace A] (_ : MDPSpec S A) : Type (max u v) :=
  Hist S A
