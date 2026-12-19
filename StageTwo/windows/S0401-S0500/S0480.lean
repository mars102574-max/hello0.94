import Joins.G05
import Direct300.Search

namespace Direct300.S0480
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1893217101 1896960359 5581455925 5593087895

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0480
