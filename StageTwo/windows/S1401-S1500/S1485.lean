import Joins.G15
import Direct300.Search

namespace Direct300.S1485
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5538781893 5542334159 17275379976 17287024984

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1485
