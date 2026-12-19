import Joins.G74
import Direct300.Search

namespace Direct300.S7357
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25477483452 25480790430 85651710111 85663354061

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7357
