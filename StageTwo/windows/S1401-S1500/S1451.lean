import Joins.G15
import Direct300.Search

namespace Direct300.S1451
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5417938479 5421494553 16879449654 16891094665

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1451
