import Joins.G62
import Direct300.Search

namespace Direct300.S6121
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21374238025 21377571460 71259788648 71271432594

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6121
