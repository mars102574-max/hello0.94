import Joins.G11
import Direct300.Search

namespace Direct300.S1015
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3856000101 3859611866 11804559671 11816191641

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1015
