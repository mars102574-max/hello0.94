import Joins.G91
import Direct300.Search

namespace Direct300.S9053
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31060309230 31063586856 105399848303 105411492256

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9053
