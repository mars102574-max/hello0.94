import Joins.G22
import Direct300.Search

namespace Direct300.S2151
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7883358922 7886851355 25030956257 25042601266

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2151
