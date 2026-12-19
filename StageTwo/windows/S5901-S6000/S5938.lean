import Joins.G60
import Direct300.Search

namespace Direct300.S5938
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20763816128 20767153970 69128945904 69140589854

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5938
