import Joins.G44
import Direct300.Search

namespace Direct300.S4350
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15428943418 15432327407 50638331990 50649976998

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4350
