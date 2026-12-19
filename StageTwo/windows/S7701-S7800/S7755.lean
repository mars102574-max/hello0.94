import Joins.G78
import Direct300.Search

namespace Direct300.S7755
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26792156969 26795456443 90286001976 90297645925

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7755
