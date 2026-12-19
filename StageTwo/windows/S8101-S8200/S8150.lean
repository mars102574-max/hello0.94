import Joins.G82
import Direct300.Search

namespace Direct300.S8150
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28094049012 28097341441 94885361992 94897005940

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8150
