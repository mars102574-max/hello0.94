import Joins.G02
import Direct300.Search

namespace Direct300.S0154
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 642233105 646200962 1782886365 1794534879

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0154
