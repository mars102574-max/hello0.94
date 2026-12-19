import Joins.G41
import Direct300.Search

namespace Direct300.S4093
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14558095050 14561488156 47645564565 47657209575

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4093
