import Joins.G93
import Direct300.Search

namespace Direct300.S9201
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31545230194 31548505546 107123152816 107134796765

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9201
