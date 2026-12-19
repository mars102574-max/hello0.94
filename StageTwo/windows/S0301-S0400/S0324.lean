import Joins.G04
import Direct300.Search

namespace Direct300.S0324
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1303237090 1307062525 3764661525 3776321790

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0324
