import Joins.G22
import Direct300.Search

namespace Direct300.S2163
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7925263259 7928754809 25170696370 25182341379

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2163
