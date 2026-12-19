import Joins.G46
import Direct300.Search

namespace Direct300.S4590
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16240068283 16243443966 53432902108 53444546057

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4590
