import Joins.G93
import Direct300.Search

namespace Direct300.S9274
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31784291003 31787565248 107973161124 107984805071

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9274
