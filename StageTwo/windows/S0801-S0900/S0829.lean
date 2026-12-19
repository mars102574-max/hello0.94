import Joins.G09
import Direct300.Search

namespace Direct300.S0829
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3181090423 3184736841 9641013321 9652645292

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0829
