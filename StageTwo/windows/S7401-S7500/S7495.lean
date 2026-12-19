import Joins.G75
import Direct300.Search

namespace Direct300.S7495
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25933664212 25936968540 87258575129 87270219081

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7495
