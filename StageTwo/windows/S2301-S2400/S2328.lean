import Joins.G24
import Direct300.Search

namespace Direct300.S2328
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8500402452 8503882371 27092122923 27103767933

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2328
