import Joins.G67
import Direct300.Search

namespace Direct300.S6637
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23091235714 23094557457 77268066539 77279710490

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6637
