import Joins.G56
import Direct300.Search

namespace Direct300.S5583
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19577300911 19580647736 64995343868 65006987814

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5583
