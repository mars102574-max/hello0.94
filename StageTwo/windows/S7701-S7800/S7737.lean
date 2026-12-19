import Joins.G78
import Direct300.Search

namespace Direct300.S7737
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26732763294 26736063098 90076410888 90088054834

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7737
