import Joins.G52
import Direct300.Search

namespace Direct300.S5152
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18132311541 18135670146 59976801674 59988445622

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5152
