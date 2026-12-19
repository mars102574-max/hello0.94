import Joins.G47
import Direct300.Search

namespace Direct300.S4660
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16476288343 16479661778 54247978566 54259622513

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4660
