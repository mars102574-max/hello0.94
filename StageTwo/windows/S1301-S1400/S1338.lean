import Joins.G14
import Direct300.Search

namespace Direct300.S1338
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5015350075 5018919538 15563563592 15575208598

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1338
