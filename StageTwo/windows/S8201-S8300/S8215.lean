import Joins.G83
import Direct300.Search

namespace Direct300.S8215
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28308020914 28311312219 95642218704 95653862651

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8215
