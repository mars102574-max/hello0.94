import Joins.G74
import Direct300.Search

namespace Direct300.S7317
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25345188401 25348496157 85185952138 85197596087

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7317
