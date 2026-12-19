import Joins.G11
import Direct300.Search

namespace Direct300.S1020
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3874057257 3877668188 11862719520 11874351489

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1020
