import Joins.G12
import Direct300.Search

namespace Direct300.S1180
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4449803370 4453389761 13723834658 13735466626

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1180
