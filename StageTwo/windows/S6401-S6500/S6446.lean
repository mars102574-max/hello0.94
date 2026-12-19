import Joins.G65
import Direct300.Search

namespace Direct300.S6446
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22456380907 22459706859 75044072204 75055716154

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6446
