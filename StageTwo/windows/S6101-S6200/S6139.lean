import Joins.G62
import Direct300.Search

namespace Direct300.S6139
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21434236248 21437569259 71469379734 71481023687

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6139
