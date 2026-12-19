import Joins.G90
import Direct300.Search

namespace Direct300.S8914
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30604567727 30607847524 103781339339 103792983288

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8914
