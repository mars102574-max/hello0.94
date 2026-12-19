import Joins.G28
import Direct300.Search

namespace Direct300.S2751
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9966726115 9970179898 32017961912 32029606922

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2751
