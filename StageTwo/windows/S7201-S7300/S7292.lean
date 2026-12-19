import Joins.G73
import Direct300.Search

namespace Direct300.S7292
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25262488147 25265796392 84894853402 84906497352

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7292
