import Joins.G81
import Direct300.Search

namespace Direct300.S8080
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27863535667 27866829317 94070285533 94081929481

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8080
