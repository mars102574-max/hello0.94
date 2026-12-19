import Joins.G57
import Direct300.Search

namespace Direct300.S5613
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19677694320 19681040363 65344662350 65356306299

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5613
