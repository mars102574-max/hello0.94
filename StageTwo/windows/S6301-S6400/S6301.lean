import Joins.G64
import Direct300.Search

namespace Direct300.S6301
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21973878885 21977208124 73355699542 73367343490

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6301
