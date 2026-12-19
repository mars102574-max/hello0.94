import Joins.G56
import Direct300.Search

namespace Direct300.S5518
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19359700860 19363049398 64238487154 64250131105

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5518
