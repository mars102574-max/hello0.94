import Joins.G60
import Direct300.Search

namespace Direct300.S5956
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20823893541 20827230943 69338536993 69350180943

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5956
