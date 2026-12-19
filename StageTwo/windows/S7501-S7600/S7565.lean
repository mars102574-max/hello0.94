import Joins.G76
import Direct300.Search

namespace Direct300.S7565
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26164921356 26168224359 88073651588 88085295537

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7565
