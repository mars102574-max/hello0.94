import Joins.G61
import Direct300.Search

namespace Direct300.S6087
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21260887087 21264221331 70863894366 70875538317

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6087
