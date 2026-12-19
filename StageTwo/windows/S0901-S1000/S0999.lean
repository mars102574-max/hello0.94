import Joins.G10
import Direct300.Search

namespace Direct300.S0999
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3798189003 3801803465 11618448157 11630080128

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0999
