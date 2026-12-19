import Joins.G12
import Direct300.Search

namespace Direct300.S1190
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4485660922 4489245902 13840154354 13851786323

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1190
