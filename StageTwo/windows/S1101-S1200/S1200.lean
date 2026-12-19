import Joins.G12
import Direct300.Search

namespace Direct300.S1200
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4521528524 4525116122 13956552290 13968197300

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1200
