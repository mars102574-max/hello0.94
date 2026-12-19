import Joins.G58
import Direct300.Search

namespace Direct300.S5774
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20216075503 20219417421 67219338204 67230982154

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5774
