import Joins.G06
import Direct300.Search

namespace Direct300.S0524
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2057573519 2061300900 6093262587 6104894556

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0524
