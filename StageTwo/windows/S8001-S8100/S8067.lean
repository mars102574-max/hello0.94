import Joins.G81
import Direct300.Search

namespace Direct300.S8067
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27820716614 27824010492 93918914192 93930558140

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8067
