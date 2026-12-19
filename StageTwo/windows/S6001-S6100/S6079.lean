import Joins.G61
import Direct300.Search

namespace Direct300.S6079
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21234212281 21237546715 70770742771 70782386720

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6079
