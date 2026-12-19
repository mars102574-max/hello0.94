import Joins.G19
import Direct300.Search

namespace Direct300.S1822
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6730097584 6733616577 21199748153 21211393162

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1822
