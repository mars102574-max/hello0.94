import Joins.G41
import Direct300.Search

namespace Direct300.S4092
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14554701908 14558095050 47633919556 47645564565

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4092
