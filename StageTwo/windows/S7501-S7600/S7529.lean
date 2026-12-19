import Joins.G76
import Direct300.Search

namespace Direct300.S7529
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26046000690 26049304373 87654469409 87666113361

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7529
