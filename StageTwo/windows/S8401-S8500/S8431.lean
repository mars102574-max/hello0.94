import Joins.G85
import Direct300.Search

namespace Direct300.S8431
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29018546966 29021834605 98157311775 98168955723

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8431
