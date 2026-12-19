import Joins.G70
import Direct300.Search

namespace Direct300.S6951
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24133214559 24136529659 80924266654 80935910604

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6951
