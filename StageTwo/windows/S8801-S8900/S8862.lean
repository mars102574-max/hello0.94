import Joins.G89
import Direct300.Search

namespace Direct300.S8862
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30433996525 30437277144 103175853967 103187497917

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8862
