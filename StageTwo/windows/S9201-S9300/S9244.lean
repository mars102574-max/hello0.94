import Joins.G93
import Direct300.Search

namespace Direct300.S9244
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31686056611 31689331310 107623842643 107635486591

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9244
