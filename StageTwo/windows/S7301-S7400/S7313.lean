import Joins.G74
import Direct300.Search

namespace Direct300.S7313
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25331957181 25335265015 85139376339 85151020288

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7313
