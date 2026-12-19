import Joins.G06
import Direct300.Search

namespace Direct300.S0522
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2050117723 2053845794 6069998647 6081630618

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0522
