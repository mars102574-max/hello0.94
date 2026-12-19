import Joins.G03
import Direct300.Search

namespace Direct300.S0290
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1172809547 1176656127 3368212473 3379872739

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0290
