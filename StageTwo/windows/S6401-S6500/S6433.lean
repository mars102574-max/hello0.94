import Joins.G65
import Direct300.Search

namespace Direct300.S6433
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22413141491 22416467735 74892700860 74904344812

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6433
