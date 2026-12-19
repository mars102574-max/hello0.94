import Joins.G41
import Direct300.Search

namespace Direct300.S4039
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14374812622 14378207723 47016734055 47028379066

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4039
