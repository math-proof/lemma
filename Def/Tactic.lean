module
public meta import Def.Tactic.Logic
public import Syntax.Tactic.Logic
@[expose] public section


open Lean Elab.Tactic Meta Parser.Tactic in
@[tactic mp]
meta def evalMp : Tactic
| `(tactic| mp [ $[ $h₀ ],* ] $[$loc:location]?) => employModusPonens `mp h₀ loc false
| _ => throwError "Usage: mp [ <term>,+ ] at <location>?"
