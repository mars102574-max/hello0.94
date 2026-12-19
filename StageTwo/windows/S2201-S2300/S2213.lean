import Joins.G23
import Direct300.Search

namespace Direct300.S2213
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8099751600 8103239526 25752946840 25764591848

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2213
