import Joins.G20
import Direct300.Search

namespace Direct300.S1963
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7225425948 7228932966 22841694484 22853339494

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1963
