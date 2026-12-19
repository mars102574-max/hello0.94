import Joins.G08
import Direct300.Search

namespace Direct300.S0708
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2738246572 2741920449 8233544998 8245176966

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0708
