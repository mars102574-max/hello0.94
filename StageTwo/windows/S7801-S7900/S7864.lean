import Joins.G79
import Direct300.Search

namespace Direct300.S7864
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27151692364 27154989856 91555192462 91566836411

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7864
