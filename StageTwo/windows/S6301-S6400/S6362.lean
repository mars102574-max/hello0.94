import Joins.G64
import Direct300.Search

namespace Direct300.S6362
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22176920615 22180248462 74065980453 74077624404

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6362
