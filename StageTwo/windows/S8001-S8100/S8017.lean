import Joins.G81
import Direct300.Search

namespace Direct300.S8017
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27656000247 27659295007 93336716720 93348360671

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8017
