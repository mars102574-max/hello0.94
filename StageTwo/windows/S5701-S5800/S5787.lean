import Joins.G58
import Direct300.Search

namespace Direct300.S5787
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20259518465 20262860055 67370709545 67382353493

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5787
