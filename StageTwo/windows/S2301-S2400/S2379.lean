import Joins.G24
import Direct300.Search

namespace Direct300.S2379
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8677792611 8681269115 27686018406 27697663415

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2379
