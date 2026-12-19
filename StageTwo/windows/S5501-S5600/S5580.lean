import Joins.G56
import Direct300.Search

namespace Direct300.S5580
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19567260276 19570607181 64960412017 64972055969

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5580
