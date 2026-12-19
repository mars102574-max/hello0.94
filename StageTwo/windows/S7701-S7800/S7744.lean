import Joins.G78
import Direct300.Search

namespace Direct300.S7744
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26755861541 26759161217 90157918534 90169562482

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7744
