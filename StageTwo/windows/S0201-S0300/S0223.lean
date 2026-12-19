import Joins.G03
import Direct300.Search

namespace Direct300.S0223
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 913435324 917332952 2586974630 2598634898

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0223
