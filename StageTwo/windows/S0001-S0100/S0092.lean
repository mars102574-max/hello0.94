import Joins.G01
import Direct300.Search

namespace Direct300.S0092
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 391985156 395993708 1057377781 1068832060

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0092
