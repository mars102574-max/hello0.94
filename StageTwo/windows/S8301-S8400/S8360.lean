import Joins.G84
import Direct300.Search

namespace Direct300.S8360
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28785081654 28788370488 97330591365 97342235317

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8360
