import Joins.G93
import Direct300.Search

namespace Direct300.S9232
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31646759039 31650033920 107484115248 107495759198

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9232
