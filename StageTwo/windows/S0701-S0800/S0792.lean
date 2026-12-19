import Joins.G08
import Direct300.Search

namespace Direct300.S0792
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3046023990 3049678313 9210630446 9222262417

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0792
