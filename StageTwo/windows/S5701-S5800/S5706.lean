import Joins.G58
import Direct300.Search

namespace Direct300.S5706
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19988765652 19992109296 66427549644 66439193591

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5706
