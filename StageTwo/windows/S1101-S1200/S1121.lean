import Joins.G12
import Direct300.Search

namespace Direct300.S1121
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4237950596 4241545589 13037548450 13049180420

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1121
