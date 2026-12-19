import Joins.G53
import Direct300.Search

namespace Direct300.S5285
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18578757670 18582112530 61525446943 61537090894

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5285
