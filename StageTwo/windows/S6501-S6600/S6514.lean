import Joins.G66
import Direct300.Search

namespace Direct300.S6514
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22682494827 22685819265 75835860762 75847504711

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6514
