import Joins.G62
import Direct300.Search

namespace Direct300.S6109
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21334234947 21337568667 71120061255 71131705203

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6109
