import Joins.G67
import Direct300.Search

namespace Direct300.S6677
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23224088528 23227409406 77733824515 77745468466

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6677
