import Joins.G48
import Direct300.Search

namespace Direct300.S4723
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16688752891 16692124335 54981547377 54993191325

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4723
