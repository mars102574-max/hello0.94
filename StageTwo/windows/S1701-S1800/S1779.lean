import Joins.G18
import Direct300.Search

namespace Direct300.S1779
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6578696445 6582219292 20699012750 20710657758

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1779
