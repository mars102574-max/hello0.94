import Joins.G62
import Direct300.Search

namespace Direct300.S6106
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21324233643 21327567435 71085129404 71096773356

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6106
