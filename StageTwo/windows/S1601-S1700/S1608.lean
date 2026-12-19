import Joins.G17
import Direct300.Search

namespace Direct300.S1608
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5974904913 5978444160 18707716137 18719361146

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1608
