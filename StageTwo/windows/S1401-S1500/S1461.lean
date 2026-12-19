import Joins.G15
import Direct300.Search

namespace Direct300.S1461
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5453494125 5457049069 16995899750 17007544760

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1461
