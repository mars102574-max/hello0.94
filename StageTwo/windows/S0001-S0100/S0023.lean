import Joins.G01
import Direct300.Search

namespace Direct300.S0023
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 104096693 108511808 258833337 270528772

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0023
