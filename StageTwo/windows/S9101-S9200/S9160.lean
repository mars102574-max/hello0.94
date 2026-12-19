import Joins.G92
import Direct300.Search

namespace Direct300.S9160
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31410927628 31414203606 106645750892 106657394842

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9160
