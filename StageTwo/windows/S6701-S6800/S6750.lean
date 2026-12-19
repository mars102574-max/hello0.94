import Joins.G68
import Direct300.Search

namespace Direct300.S6750
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23466456169 23469775482 78583832824 78595476772

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6750
