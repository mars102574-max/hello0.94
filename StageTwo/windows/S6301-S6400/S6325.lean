import Joins.G64
import Direct300.Search

namespace Direct300.S6325
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22053774298 22057102987 73635154327 73646798275

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6325
