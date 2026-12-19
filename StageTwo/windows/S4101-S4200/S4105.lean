import Joins.G42
import Direct300.Search

namespace Direct300.S4105
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14598809901 14602202567 47785304679 47796949688

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4105
