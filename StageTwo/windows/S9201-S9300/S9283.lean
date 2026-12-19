import Joins.G93
import Direct300.Search

namespace Direct300.S9283
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31813758669 31817032779 108077956668 108089600618

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9283
