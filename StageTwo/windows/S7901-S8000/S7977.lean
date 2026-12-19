import Joins.G80
import Direct300.Search

namespace Direct300.S7977
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27524195350 27527490818 92870958745 92882602693

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7977
