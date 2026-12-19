import Joins.G05
import Direct300.Search

namespace Direct300.S0413
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1641508340 1645279120 4802113960 4813745931

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0413
