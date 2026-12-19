import Joins.G67
import Direct300.Search

namespace Direct300.S6622
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23041406972 23044729040 77093407300 77105051248

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6622
