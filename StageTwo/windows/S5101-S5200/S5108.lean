import Joins.G52
import Direct300.Search

namespace Direct300.S5108
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17984504551 17987864419 59464467899 59476111850

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5108
