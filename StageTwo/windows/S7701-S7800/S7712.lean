import Joins.G78
import Direct300.Search

namespace Direct300.S7712
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26650262200 26653562465 89785312150 89796956100

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7712
