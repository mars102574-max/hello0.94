import Joins.G71
import Direct300.Search

namespace Direct300.S7013
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24338711854 24342025681 81646191517 81657835468

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7013
