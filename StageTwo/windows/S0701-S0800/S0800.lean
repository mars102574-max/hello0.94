import Joins.G08
import Direct300.Search

namespace Direct300.S0800
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3075252460 3078905040 9303686203 9315318173

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0800
