import Joins.G54
import Direct300.Search

namespace Direct300.S5313
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18672683256 18676037340 61851477525 61863121475

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5313
