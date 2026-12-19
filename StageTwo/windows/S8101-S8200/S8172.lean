import Joins.G82
import Direct300.Search

namespace Direct300.S8172
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28166478453 28169770501 95141528880 95153172828

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8172
