import Joins.G56
import Direct300.Search

namespace Direct300.S5521
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19369746394 19373094852 64273419003 64285062952

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5521
