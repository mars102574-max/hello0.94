import Joins.G71
import Direct300.Search

namespace Direct300.S7012
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24335398007 24338711854 81634547568 81646191517

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7012
