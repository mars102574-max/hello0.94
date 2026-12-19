import Joins.G78
import Direct300.Search

namespace Direct300.S7778
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26868040249 26871339302 90553812814 90565456761

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7778
