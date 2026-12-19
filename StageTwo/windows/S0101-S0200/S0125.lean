import Joins.G02
import Direct300.Search

namespace Direct300.S0125
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 526543672 530554561 1445079473 1456727986

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0125
