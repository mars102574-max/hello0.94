import Joins.G78
import Direct300.Search

namespace Direct300.S7716
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26663463149 26666763340 89831887950 89843531901

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7716
