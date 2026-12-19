import Joins.G17
import Direct300.Search

namespace Direct300.S1642
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6095182868 6098718707 19103646458 19115291466

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1642
