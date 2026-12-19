import Joins.G11
import Direct300.Search

namespace Direct300.S1083
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4101228345 4104829143 12595533606 12607165574

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1083
