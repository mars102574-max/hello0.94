import Joins.G88
import Direct300.Search

namespace Direct300.S8782
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30171495469 30174777363 102244338015 102255981966

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8782
