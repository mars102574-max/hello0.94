import Joins.G79
import Direct300.Search

namespace Direct300.S7889
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27234124259 27237421301 91846291196 91857935147

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7889
