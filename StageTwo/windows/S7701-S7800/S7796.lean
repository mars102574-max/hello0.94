import Joins.G78
import Direct300.Search

namespace Direct300.S7796
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26927420421 26930719147 90763403900 90775047852

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7796
