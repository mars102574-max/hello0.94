import Joins.G53
import Direct300.Search

namespace Direct300.S5249
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18457964182 18461320045 61106264765 61117908715

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5249
