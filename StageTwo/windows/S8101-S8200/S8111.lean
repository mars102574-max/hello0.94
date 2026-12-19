import Joins.G82
import Direct300.Search

namespace Direct300.S8111
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27965630696 27968923804 94431247965 94442891912

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8111
