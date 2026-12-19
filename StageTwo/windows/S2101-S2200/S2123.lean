import Joins.G22
import Direct300.Search

namespace Direct300.S2123
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7785540664 7789035180 24704895990 24716541001

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2123
