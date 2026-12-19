import Joins.G16
import Direct300.Search

namespace Direct300.S1506
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5613356385 5616906347 17519925174 17531570183

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1506
