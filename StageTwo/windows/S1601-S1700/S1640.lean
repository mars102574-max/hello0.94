import Joins.G17
import Direct300.Search

namespace Direct300.S1640
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6088110891 6091646929 19080356436 19092001446

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1640
