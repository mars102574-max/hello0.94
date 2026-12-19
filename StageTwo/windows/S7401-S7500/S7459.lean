import Joins.G75
import Direct300.Search

namespace Direct300.S7459
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25814695744 25818000758 86839392951 86851036902

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7459
