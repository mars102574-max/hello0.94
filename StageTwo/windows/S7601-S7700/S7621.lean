import Joins.G77
import Direct300.Search

namespace Direct300.S7621
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26349860612 26353162565 88725712756 88737356704

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7621
