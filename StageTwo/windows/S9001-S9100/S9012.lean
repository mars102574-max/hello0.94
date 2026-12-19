import Joins.G91
import Direct300.Search

namespace Direct300.S9012
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30925913236 30929191498 104922446381 104934090330

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9012
