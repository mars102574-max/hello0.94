import Joins.G78
import Direct300.Search

namespace Direct300.S7777
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26864741177 26868040249 90542168864 90553812814

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7777
