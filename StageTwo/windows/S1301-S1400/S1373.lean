import Joins.G14
import Direct300.Search

namespace Direct300.S1373
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5140208274 5143773462 15971138921 15982783930

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1373
