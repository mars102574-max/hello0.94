import Joins.G51
import Direct300.Search

namespace Direct300.S5099
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17954264445 17957624572 59359672354 59371316303

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5099
