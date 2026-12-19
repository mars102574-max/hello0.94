import Joins.G24
import Direct300.Search

namespace Direct300.S2319
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8469080131 8472560660 26987317841 26998962848

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2319
