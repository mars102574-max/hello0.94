import Joins.G73
import Direct300.Search

namespace Direct300.S7226
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25044100527 25047410071 84126352740 84137996690

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7226
