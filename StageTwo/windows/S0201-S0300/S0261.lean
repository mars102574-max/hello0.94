import Joins.G03
import Direct300.Search

namespace Direct300.S0261
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1060959727 1064826619 3030064750 3041725017

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0261
