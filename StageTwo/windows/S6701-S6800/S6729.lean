import Joins.G68
import Direct300.Search

namespace Direct300.S6729
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23396745661 23400065422 78339309887 78350953835

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6729
