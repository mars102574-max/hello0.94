import Joins.G70
import Direct300.Search

namespace Direct300.S6965
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24179624080 24182938891 81087281945 81098925894

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6965
