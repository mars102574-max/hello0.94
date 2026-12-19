import Joins.G11
import Direct300.Search

namespace Direct300.S1022
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3881278953 3884889553 11885983456 11897615428

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1022
