import Joins.G14
import Direct300.Search

namespace Direct300.S1360
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5093849824 5097416587 15819753796 15831398808

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1360
