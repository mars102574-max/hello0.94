import Joins.G76
import Direct300.Search

namespace Direct300.S7534
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26062518913 26065822501 87712689158 87724333107

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7534
