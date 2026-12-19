import Joins.G24
import Direct300.Search

namespace Direct300.S2361
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8615204184 8618681884 27476408237 27488053245

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2361
