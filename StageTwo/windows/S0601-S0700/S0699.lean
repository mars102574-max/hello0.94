import Joins.G07
import Direct300.Search

namespace Direct300.S0699
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2705170482 2708846603 8128857272 8140489241

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0699
