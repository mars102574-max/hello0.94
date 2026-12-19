import Joins.G91
import Direct300.Search

namespace Direct300.S9068
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31109471982 31112749375 105574507545 105586151495

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9068
