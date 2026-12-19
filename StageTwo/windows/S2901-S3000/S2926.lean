import Joins.G30
import Direct300.Search

namespace Direct300.S2926
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10570297310 10573741536 34055838562 34067483573

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2926
