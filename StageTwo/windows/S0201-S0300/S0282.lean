import Joins.G03
import Direct300.Search

namespace Direct300.S0282
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1142012840 1145864792 3274930341 3286590608

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0282
