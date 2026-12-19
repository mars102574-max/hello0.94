import Joins.G76
import Direct300.Search

namespace Direct300.S7511
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25986531169 25989835192 87444878321 87456522270

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7511
