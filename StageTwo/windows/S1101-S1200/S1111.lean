import Joins.G12
import Direct300.Search

namespace Direct300.S1111
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4201992392 4205588891 12921228755 12932860723

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1111
