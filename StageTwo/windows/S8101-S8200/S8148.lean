import Joins.G82
import Direct300.Search

namespace Direct300.S8148
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28087464101 28090756565 94862074093 94873718043

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8148
