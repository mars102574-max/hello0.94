import Joins.G64
import Direct300.Search

namespace Direct300.S6320
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22037130508 22040459311 73576934580 73588578527

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6320
