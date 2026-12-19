import Joins.G02
import Direct300.Search

namespace Direct300.S0150
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 626348284 630321518 1736292312 1747940825

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0150
