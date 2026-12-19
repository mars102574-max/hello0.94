import Joins.G13
import Direct300.Search

namespace Direct300.S1219
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4589669160 4593254129 14177807470 14189452476

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1219
