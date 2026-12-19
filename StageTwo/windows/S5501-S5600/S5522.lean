import Joins.G56
import Direct300.Search

namespace Direct300.S5522
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19373094852 19376443284 64285062952 64296706902

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5522
