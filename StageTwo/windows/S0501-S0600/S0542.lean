import Joins.G06
import Direct300.Search

namespace Direct300.S0542
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2124614366 2128335668 6302638041 6314270011

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0542
