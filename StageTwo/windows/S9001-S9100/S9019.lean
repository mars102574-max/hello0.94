import Joins.G91
import Direct300.Search

namespace Direct300.S9019
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30948860743 30952138896 105003954026 105015597975

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9019
