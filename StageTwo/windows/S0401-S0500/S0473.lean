import Joins.G05
import Direct300.Search

namespace Direct300.S0473
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1867003630 1870749560 5500032138 5511664107

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0473
