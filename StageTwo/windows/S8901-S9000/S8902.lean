import Joins.G90
import Direct300.Search

namespace Direct300.S8902
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30565208933 30568488919 103641611944 103653255891

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8902
