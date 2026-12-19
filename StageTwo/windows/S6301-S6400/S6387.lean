import Joins.G64
import Direct300.Search

namespace Direct300.S6387
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22260109970 22263437250 74357079188 74368723138

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6387
