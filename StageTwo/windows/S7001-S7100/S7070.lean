import Joins.G71
import Direct300.Search

namespace Direct300.S7070
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24527567455 24530880122 82309896632 82321540581

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7070
