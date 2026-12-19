import Joins.G80
import Direct300.Search

namespace Direct300.S7923
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27346213602 27349510033 92242185477 92253829424

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7923
