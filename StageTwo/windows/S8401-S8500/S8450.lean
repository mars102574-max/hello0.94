import Joins.G85
import Direct300.Search

namespace Direct300.S8450
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29081009256 29084296577 98378546814 98390190761

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8450
