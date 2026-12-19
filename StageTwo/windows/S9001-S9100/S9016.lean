import Joins.G91
import Direct300.Search

namespace Direct300.S9016
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30939026190 30942304390 104969022176 104980666127

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9016
