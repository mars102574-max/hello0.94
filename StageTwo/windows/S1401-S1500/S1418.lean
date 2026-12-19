import Joins.G15
import Direct300.Search

namespace Direct300.S1418
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5300523891 5304083754 16495164344 16506809353

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1418
