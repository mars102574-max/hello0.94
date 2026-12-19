import Joins.G27
import Direct300.Search

namespace Direct300.S2611
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9482628363 9486090281 30387660594 30399305603

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2611
