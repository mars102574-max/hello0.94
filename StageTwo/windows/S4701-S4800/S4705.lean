import Joins.G48
import Direct300.Search

namespace Direct300.S4705
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16628061526 16631433536 54771956289 54783600238

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4705
