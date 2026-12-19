import Joins.G78
import Direct300.Search

namespace Direct300.S7800
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26940615213 26943913866 90809979699 90821623650

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7800
