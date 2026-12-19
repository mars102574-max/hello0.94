import Joins.G75
import Direct300.Search

namespace Direct300.S7429
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25715536436 25718842024 86490074470 86501718418

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7429
