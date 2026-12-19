import Joins.G20
import Direct300.Search

namespace Direct300.S1941
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7148250826 7151759649 22585504276 22597149284

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1941
