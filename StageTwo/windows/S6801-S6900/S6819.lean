import Joins.G69
import Direct300.Search

namespace Direct300.S6819
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23695439007 23698756859 79387265331 79398909281

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6819
