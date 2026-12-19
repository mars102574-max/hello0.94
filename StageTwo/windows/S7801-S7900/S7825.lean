import Joins.G79
import Direct300.Search

namespace Direct300.S7825
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27023076066 27026374264 91101078433 91112722383

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7825
