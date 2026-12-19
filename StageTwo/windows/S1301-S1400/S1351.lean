import Joins.G14
import Direct300.Search

namespace Direct300.S1351
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5061743473 5065311334 15714948714 15726593721

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1351
