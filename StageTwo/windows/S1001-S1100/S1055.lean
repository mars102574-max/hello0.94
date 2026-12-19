import Joins.G11
import Direct300.Search

namespace Direct300.S1055
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4000342160 4003947381 12269838456 12281470427

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1055
