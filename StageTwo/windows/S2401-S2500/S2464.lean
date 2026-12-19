import Joins.G25
import Direct300.Search

namespace Direct300.S2464
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8973062282 8976533269 28675844208 28687489216

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2464
