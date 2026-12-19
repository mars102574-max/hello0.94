import Joins.G92
import Direct300.Search

namespace Direct300.S9149
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31374890862 31378167008 106517667449 106529311398

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9149
