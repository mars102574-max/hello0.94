import Joins.G16
import Direct300.Search

namespace Direct300.S1510
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5627555581 5631105108 17566505213 17578150220

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1510
