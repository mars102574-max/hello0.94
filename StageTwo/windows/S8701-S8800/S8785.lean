import Joins.G88
import Direct300.Search

namespace Direct300.S8785
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30181341102 30184622948 102279269864 102290913815

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8785
