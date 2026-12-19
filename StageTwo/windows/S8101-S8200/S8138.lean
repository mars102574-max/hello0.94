import Joins.G82
import Direct300.Search

namespace Direct300.S8138
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28054538503 28057831141 94745634598 94757278548

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8138
