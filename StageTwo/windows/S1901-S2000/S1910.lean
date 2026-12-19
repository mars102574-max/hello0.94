import Joins.G20
import Direct300.Search

namespace Direct300.S1910
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7039436090 7042947496 22224508982 22236153992

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1910
