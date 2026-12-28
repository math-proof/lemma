module
public import Instance.Finite.Irr
@[expose] public section


namespace BurnsidePaqb

section

variable (G : Type) [Group G] [Fintype G]

noncomputable instance : Fintype (Irr G) := Fintype.ofFinite _

end

end BurnsidePaqb
