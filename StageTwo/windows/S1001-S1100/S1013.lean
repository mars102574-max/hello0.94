import Joins.G11
import Direct300.Search

namespace Direct300.S1013
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3848776070 3852388169 11781295733 11792927701

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1013
