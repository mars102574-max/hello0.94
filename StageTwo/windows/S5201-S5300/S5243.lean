import Joins.G53
import Direct300.Search

namespace Direct300.S5243
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18437828415 18441184446 61036401070 61048045018

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5243
