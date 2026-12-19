import Joins.G45
import Direct300.Search

namespace Direct300.S4411
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15635291963 15638673567 51348635164 51360279114

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4411
