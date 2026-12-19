import Joins.G61
import Direct300.Search

namespace Direct300.S6052
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21144173522 21147508602 70456356139 70468000088

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6052
