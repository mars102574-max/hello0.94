import Joins.G14
import Direct300.Search

namespace Direct300.S1380
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5165162067 5168726415 16052653985 16064298996

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1380
