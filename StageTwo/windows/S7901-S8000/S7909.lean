import Joins.G80
import Direct300.Search

namespace Direct300.S7909
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27300061679 27303358361 92079170185 92090814133

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7909
