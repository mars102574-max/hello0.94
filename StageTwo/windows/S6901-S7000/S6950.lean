import Joins.G70
import Direct300.Search

namespace Direct300.S6950
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24129899439 24133214559 80912622706 80924266654

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6950
