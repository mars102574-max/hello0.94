import Joins.G41
import Direct300.Search

namespace Direct300.S4062
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14452890534 14456284781 47284569273 47296214281

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4062
