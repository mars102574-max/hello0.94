import Joins.G17
import Direct300.Search

namespace Direct300.S1602
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5953667298 5957207154 18637846081 18649491088

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1602
