import Joins.G73
import Direct300.Search

namespace Direct300.S7289
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25252563294 25255871598 84859921551 84871565501

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7289
