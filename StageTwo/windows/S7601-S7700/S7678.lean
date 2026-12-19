import Joins.G77
import Direct300.Search

namespace Direct300.S7678
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26538042214 26541343107 89389417871 89401061821

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7678
