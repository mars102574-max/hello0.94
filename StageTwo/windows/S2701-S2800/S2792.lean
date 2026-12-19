import Joins.G28
import Direct300.Search

namespace Direct300.S2792
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10108285147 10111736633 32495407298 32507052308

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2792
