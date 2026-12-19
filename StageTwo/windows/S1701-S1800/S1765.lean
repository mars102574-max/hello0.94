import Joins.G18
import Direct300.Search

namespace Direct300.S1765
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6529367020 6532891144 20535982617 20547627625

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1765
