import Joins.G81
import Direct300.Search

namespace Direct300.S8007
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27623051680 27626346617 93220277225 93231921177

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8007
