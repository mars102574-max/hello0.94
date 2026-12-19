import Joins.G62
import Direct300.Search

namespace Direct300.S6195
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21620848574 21624180269 72121440901 72133084853

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6195
