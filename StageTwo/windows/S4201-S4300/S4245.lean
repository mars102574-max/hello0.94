import Joins.G43
import Direct300.Search

namespace Direct300.S4245
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15073431820 15076819462 49415605998 49427251010

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4245
