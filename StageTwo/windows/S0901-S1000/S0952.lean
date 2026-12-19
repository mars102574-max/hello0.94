import Joins.G10
import Direct300.Search

namespace Direct300.S0952
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3628114113 3631736778 11071745586 11083377556

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0952
