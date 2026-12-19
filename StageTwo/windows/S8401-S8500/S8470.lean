import Joins.G85
import Direct300.Search

namespace Direct300.S8470
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29146752523 29150039511 98611425802 98623069750

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8470
