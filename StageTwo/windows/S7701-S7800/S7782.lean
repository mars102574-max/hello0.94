import Joins.G78
import Direct300.Search

namespace Direct300.S7782
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26881236354 26884535334 90600388611 90612032559

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7782
