import Joins.G12
import Direct300.Search

namespace Direct300.S1123
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4245140432 4248735125 13060812390 13072444357

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1123
