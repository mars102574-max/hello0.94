import Joins.G57
import Direct300.Search

namespace Direct300.S5608
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19660963715 19664309888 65286442602 65298086551

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5608
