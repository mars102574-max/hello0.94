import Joins.G81
import Direct300.Search

namespace Direct300.S8008
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27626346617 27629641535 93231921177 93243565124

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8008
