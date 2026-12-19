import Joins.G57
import Direct300.Search

namespace Direct300.S5640
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19768028360 19771373702 65659048983 65670692932

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5640
