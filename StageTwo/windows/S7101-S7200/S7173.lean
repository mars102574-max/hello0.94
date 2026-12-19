import Joins.G72
import Direct300.Search

namespace Direct300.S7173
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24868666300 24871976897 83509223421 83520867371

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7173
