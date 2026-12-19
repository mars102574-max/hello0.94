import Joins.G77
import Direct300.Search

namespace Direct300.S7667
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26501731168 26505032265 89261334428 89272978378

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7667
