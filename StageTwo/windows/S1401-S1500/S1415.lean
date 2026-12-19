import Joins.G15
import Direct300.Search

namespace Direct300.S1415
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5289843604 5293403816 16460229317 16471874326

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1415
