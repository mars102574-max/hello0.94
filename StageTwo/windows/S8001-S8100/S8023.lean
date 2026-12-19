import Joins.G81
import Direct300.Search

namespace Direct300.S8023
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27675768539 27679063192 93406580418 93418224366

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8023
