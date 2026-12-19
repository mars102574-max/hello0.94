import Joins.G10
import Direct300.Search

namespace Direct300.S0903
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3450379730 3454011432 10501779074 10513411044

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0903
