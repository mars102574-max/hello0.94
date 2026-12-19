import Joins.G72
import Direct300.Search

namespace Direct300.S7168
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24852113017 24855423713 83451003675 83462647623

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7168
