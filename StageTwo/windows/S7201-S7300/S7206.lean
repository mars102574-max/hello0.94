import Joins.G73
import Direct300.Search

namespace Direct300.S7206
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24977905485 24981215425 83893473752 83905117700

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7206
