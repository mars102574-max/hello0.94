import Joins.G17
import Direct300.Search

namespace Direct300.S1641
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6091646929 6095182868 19092001446 19103646458

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1641
