import Joins.G52
import Direct300.Search

namespace Direct300.S5175
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18209552248 18212910198 60244612510 60256256460

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5175
