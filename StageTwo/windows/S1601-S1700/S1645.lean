import Joins.G17
import Direct300.Search

namespace Direct300.S1645
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6105790089 6109325631 19138581486 19150226495

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1645
