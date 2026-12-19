import Joins.G03
import Direct300.Search

namespace Direct300.S0263
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1068692769 1072558182 3053385280 3065045546

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0263
