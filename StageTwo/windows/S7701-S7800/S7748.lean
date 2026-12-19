import Joins.G78
import Direct300.Search

namespace Direct300.S7748
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26769060135 26772359738 90204494330 90216138281

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7748
