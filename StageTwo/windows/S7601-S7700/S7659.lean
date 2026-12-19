import Joins.G77
import Direct300.Search

namespace Direct300.S7659
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26475321725 26478622970 89168182834 89179826781

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7659
