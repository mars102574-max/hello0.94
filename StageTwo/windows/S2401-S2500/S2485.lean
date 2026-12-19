import Joins.G25
import Direct300.Search

namespace Direct300.S2485
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9045939684 9049409341 28920389405 28932034416

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2485
