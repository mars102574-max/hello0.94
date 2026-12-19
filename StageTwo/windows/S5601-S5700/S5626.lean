import Joins.G57
import Direct300.Search

namespace Direct300.S5626
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19721190849 19724536554 65496033691 65507677640

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5626
