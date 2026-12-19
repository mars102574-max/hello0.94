import Joins.G19
import Direct300.Search

namespace Direct300.S1827
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6747691667 6751210218 21257973202 21269618209

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1827
