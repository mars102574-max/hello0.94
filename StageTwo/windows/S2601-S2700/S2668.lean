import Joins.G27
import Direct300.Search

namespace Direct300.S2668
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9679863010 9683321560 31051426130 31063071140

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2668
