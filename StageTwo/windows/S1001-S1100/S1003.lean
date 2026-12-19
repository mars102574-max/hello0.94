import Joins.G11
import Direct300.Search

namespace Direct300.S1003
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3812645831 3816259614 11664976036 11676608006

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1003
