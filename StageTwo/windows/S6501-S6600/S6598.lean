import Joins.G66
import Direct300.Search

namespace Direct300.S6598
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22961670800 22964993391 76813952514 76825596463

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6598
