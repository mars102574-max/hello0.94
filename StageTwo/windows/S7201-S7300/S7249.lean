import Joins.G73
import Direct300.Search

namespace Direct300.S7249
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25120215044 25123524134 84394163578 84405807527

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7249
