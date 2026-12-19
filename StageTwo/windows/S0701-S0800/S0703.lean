import Joins.G08
import Direct300.Search

namespace Direct300.S0703
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2719873463 2723548582 8175385151 8187017118

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0703
