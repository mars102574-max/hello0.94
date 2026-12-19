import Joins.G90
import Direct300.Search

namespace Direct300.S8971
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30791491065 30794769967 104445044454 104456688403

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8971
