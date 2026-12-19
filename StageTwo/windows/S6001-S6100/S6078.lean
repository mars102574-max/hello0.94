import Joins.G61
import Direct300.Search

namespace Direct300.S6078
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21230877823 21234212281 70759098822 70770742771

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6078
