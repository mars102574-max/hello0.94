import Joins.G04
import Direct300.Search

namespace Direct300.S0315
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1268781539 1272612326 3659719127 3671379396

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0315
