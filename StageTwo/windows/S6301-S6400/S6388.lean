import Joins.G64
import Direct300.Search

namespace Direct300.S6388
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22263437250 22266764507 74368723138 74380367086

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6388
