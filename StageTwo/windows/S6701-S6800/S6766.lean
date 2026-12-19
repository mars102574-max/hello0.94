import Joins.G68
import Direct300.Search

namespace Direct300.S6766
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23519562630 23522881603 78770136015 78781779965

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6766
