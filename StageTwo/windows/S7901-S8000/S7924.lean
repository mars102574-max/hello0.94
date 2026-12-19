import Joins.G80
import Direct300.Search

namespace Direct300.S7924
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27349510033 27352806447 92253829424 92265473375

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7924
