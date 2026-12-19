import Joins.G76
import Direct300.Search

namespace Direct300.S7556
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26135193482 26138496654 87968856044 87980499992

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7556
