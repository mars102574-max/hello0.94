import Joins.G79
import Direct300.Search

namespace Direct300.S7867
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27161584786 27164882224 91590124309 91601768258

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7867
