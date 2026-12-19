import Joins.G90
import Direct300.Search

namespace Direct300.S8916
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30611127305 30614407070 103804627237 103816271184

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8916
