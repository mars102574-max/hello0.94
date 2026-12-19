import Joins.G17
import Direct300.Search

namespace Direct300.S1612
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5989061293 5992600136 18754296172 18765941184

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1612
