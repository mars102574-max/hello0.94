import Joins.G56
import Direct300.Search

namespace Direct300.S5526
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19386488420 19389836746 64331638750 64343282698

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5526
