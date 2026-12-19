import Joins.G86
import Direct300.Search

namespace Direct300.S8503
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29255214357 29258500797 98995676131 99007320080

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8503
