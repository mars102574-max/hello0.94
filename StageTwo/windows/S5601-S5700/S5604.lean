import Joins.G57
import Direct300.Search

namespace Direct300.S5604
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19647578762 19650925040 65239866803 65251510755

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5604
