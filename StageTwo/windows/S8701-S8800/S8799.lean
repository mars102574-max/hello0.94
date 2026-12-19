import Joins.G88
import Direct300.Search

namespace Direct300.S8799
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30227285485 30230567107 102442285156 102453929106

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8799
