import Joins.G74
import Direct300.Search

namespace Direct300.S7343
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25431183725 25434490975 85488694822 85500338772

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7343
