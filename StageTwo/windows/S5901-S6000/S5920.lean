import Joins.G60
import Direct300.Search

namespace Direct300.S5920
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20703730784 20707069067 68919354817 68930998766

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5920
