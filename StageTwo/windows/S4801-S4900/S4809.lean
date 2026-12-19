import Joins.G49
import Direct300.Search

namespace Direct300.S4809
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16978583110 16981951882 55982927026 55994570977

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4809
