import Joins.G41
import Direct300.Search

namespace Direct300.S4002
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14249167671 14252564155 46585868707 46597513717

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4002
