import Joins.G14
import Direct300.Search

namespace Direct300.S1366
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5115248576 5118814610 15889623856 15901268866

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1366
