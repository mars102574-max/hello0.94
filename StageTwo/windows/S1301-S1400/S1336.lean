import Joins.G14
import Direct300.Search

namespace Direct300.S1336
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5008210775 5011780487 15540273571 15551918582

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1336
