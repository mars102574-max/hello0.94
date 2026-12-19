import Joins.G42
import Direct300.Search

namespace Direct300.S4111
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14619165351 14622557798 47855174735 47866819745

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4111
