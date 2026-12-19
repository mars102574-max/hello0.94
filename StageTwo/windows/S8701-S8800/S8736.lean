import Joins.G88
import Direct300.Search

namespace Direct300.S8736
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30020511017 30023793650 101708716341 101720360293

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8736
