import Joins.G14
import Direct300.Search

namespace Direct300.S1305
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4897487628 4901061236 15179278280 15190923289

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1305
