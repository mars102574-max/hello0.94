import Joins.G58
import Direct300.Search

namespace Direct300.S5705
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19985421982 19988765652 66415905695 66427549644

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5705
