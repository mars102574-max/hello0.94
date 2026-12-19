import Joins.G14
import Direct300.Search

namespace Direct300.S1308
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4908208070 4911781297 15214213306 15225858316

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1308
