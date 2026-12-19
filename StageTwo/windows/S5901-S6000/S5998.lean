import Joins.G60
import Direct300.Search

namespace Direct300.S5998
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20964043473 20967379854 69827582871 69839226821

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5998
