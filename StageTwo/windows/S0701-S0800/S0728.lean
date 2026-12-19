import Joins.G08
import Direct300.Search

namespace Direct300.S0728
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2811677531 2815346530 8466184392 8477816359

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0728
