import Joins.G93
import Direct300.Search

namespace Direct300.S9209
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31571432585 31574707815 107216304412 107227948360

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9209
