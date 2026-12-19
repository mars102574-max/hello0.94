import Joins.G15
import Direct300.Search

namespace Direct300.S1446
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5400156408 5403713050 16821224609 16832869619

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1446
