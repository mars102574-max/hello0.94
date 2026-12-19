import Joins.G73
import Direct300.Search

namespace Direct300.S7248
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25116905934 25120215044 84382519627 84394163578

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7248
