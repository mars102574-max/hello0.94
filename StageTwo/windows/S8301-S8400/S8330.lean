import Joins.G84
import Direct300.Search

namespace Direct300.S8330
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28686408793 28689698134 96981272882 96992916833

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8330
