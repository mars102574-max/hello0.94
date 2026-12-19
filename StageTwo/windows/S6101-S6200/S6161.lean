import Joins.G62
import Direct300.Search

namespace Direct300.S6161
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21507557024 21510889516 71725546623 71737190573

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6161
