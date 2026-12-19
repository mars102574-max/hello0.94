import Joins.G24
import Direct300.Search

namespace Direct300.S2358
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8604770682 8608248583 27441473207 27453118217

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2358
