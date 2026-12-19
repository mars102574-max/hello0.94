import Joins.G66
import Direct300.Search

namespace Direct300.S6544
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22782218353 22785542128 76185179245 76196823193

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6544
