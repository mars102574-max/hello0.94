import Joins.G81
import Direct300.Search

namespace Direct300.S8098
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27922818698 27926112033 94279876623 94291520570

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8098
