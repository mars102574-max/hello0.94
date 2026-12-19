import Joins.G76
import Direct300.Search

namespace Direct300.S7600
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26280515279 26283817625 88481189817 88492833767

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7600
