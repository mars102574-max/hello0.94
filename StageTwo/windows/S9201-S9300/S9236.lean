import Joins.G93
import Direct300.Search

namespace Direct300.S9236
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31659858472 31663133293 107530691044 107542334997

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9236
