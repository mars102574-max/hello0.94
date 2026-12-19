import Joins.G41
import Direct300.Search

namespace Direct300.S4042
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14384997812 14388392800 47051669086 47063314093

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4042
