import Joins.G91
import Direct300.Search

namespace Direct300.S9049
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31047198575 31050476262 105353272508 105364916457

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9049
