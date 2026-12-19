import Joins.G68
import Direct300.Search

namespace Direct300.S6764
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23512924620 23516243635 78746848116 78758492064

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6764
