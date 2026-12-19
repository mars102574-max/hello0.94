import Joins.G03
import Direct300.Search

namespace Direct300.S0235
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 960149658 964036993 2726897827 2738558093

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0235
