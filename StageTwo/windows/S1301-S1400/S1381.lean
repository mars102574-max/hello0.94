import Joins.G14
import Direct300.Search

namespace Direct300.S1381
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5168726415 5172290643 16064298996 16075944005

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1381
