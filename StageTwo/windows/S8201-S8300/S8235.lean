import Joins.G83
import Direct300.Search

namespace Direct300.S8235
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28373843760 28377134722 95875097692 95886741641

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8235
