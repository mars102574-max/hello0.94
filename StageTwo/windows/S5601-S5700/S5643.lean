import Joins.G57
import Direct300.Search

namespace Direct300.S5643
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19778064309 19781409573 65693980832 65705624779

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5643
