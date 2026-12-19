import Joins.G19
import Direct300.Search

namespace Direct300.S1880
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6934054601 6937568550 21875158699 21886803709

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1880
