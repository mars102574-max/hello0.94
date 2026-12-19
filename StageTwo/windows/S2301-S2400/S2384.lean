import Joins.G24
import Direct300.Search

namespace Direct300.S2384
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8695174472 8698650646 27744243453 27755888462

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2384
