import Joins.G02
import Direct300.Search

namespace Direct300.S0124
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 522531107 526543672 1433430958 1445079473

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0124
