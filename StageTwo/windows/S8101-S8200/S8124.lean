import Joins.G82
import Direct300.Search

namespace Direct300.S8124
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28008439744 28011732626 94582619306 94594263257

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8124
