import Joins.G57
import Direct300.Search

namespace Direct300.S5673
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19878411012 19881755503 66043299312 66054943262

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5673
