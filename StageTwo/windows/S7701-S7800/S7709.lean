import Joins.G78
import Direct300.Search

namespace Direct300.S7709
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26640361296 26643661616 89750380304 89762024254

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7709
