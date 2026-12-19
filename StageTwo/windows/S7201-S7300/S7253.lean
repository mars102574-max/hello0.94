import Joins.G73
import Direct300.Search

namespace Direct300.S7253
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25133451285 25136760296 84440739373 84452383323

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7253
