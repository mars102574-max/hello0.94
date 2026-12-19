import Joins.G71
import Direct300.Search

namespace Direct300.S7074
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24540818002 24544130588 82356472431 82368116380

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7074
