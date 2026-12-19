import Joins.G03
import Direct300.Search

namespace Direct300.S0226
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 925125569 929020567 2621955430 2633615695

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0226
