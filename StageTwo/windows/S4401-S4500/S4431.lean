import Joins.G45
import Direct300.Search

namespace Direct300.S4431
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15702917627 15706298557 51581514150 51593158102

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4431
