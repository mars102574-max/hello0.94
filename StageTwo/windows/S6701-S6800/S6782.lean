import Joins.G68
import Direct300.Search

namespace Direct300.S6782
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23572663651 23575982285 78956439203 78968083154

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6782
