import Joins.G39
import Direct300.Search

namespace Direct300.S3900
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13902527088 13905927458 45398077748 45409722755

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3900
