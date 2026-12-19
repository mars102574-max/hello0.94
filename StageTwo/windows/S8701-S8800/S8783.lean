import Joins.G88
import Direct300.Search

namespace Direct300.S8783
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30174777363 30178059240 102255981966 102267625913

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8783
