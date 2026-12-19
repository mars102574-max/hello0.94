import Joins.G72
import Direct300.Search

namespace Direct300.S7112
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24666682065 24669993884 82798942509 82810586458

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7112
