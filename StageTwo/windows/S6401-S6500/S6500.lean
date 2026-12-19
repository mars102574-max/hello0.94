import Joins.G65
import Direct300.Search

namespace Direct300.S6500
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22635950369 22639275117 75672845473 75684489421

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6500
