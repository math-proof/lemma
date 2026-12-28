module
public import Abbrev.SI.Type
@[expose] public section


namespace SI

open UnitsSystem in
abbrev second:Time := StandardUnit _

abbrev minute:Time := 60 • second

abbrev hour:Time := 60 • minute

abbrev day:Time := 24 • hour

abbrev week:Time := 7 • day

/-- average year length, accounting for leap years -/
abbrev year:Time := (365.25:ℝ) • day

end SI
