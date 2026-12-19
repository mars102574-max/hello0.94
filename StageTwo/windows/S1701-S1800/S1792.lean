import Joins.G18
import Direct300.Search

namespace Direct300.S1792
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6624486394 6628008066 20850397870 20862042881

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1792
