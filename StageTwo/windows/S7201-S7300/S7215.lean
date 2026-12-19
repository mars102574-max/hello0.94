import Joins.G73
import Direct300.Search

namespace Direct300.S7215
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25007694235 25011003997 83998269298 84009913248

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7215
