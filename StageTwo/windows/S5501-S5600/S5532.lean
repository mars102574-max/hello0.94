import Joins.G56
import Direct300.Search

namespace Direct300.S5532
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19406577978 19409926146 64401502445 64413146397

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5532
