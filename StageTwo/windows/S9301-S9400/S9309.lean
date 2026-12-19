import Joins.G94
import Direct300.Search

namespace Direct300.S9309
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31898880626 31902154344 108380699353 108392343301

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9309
