import Joins.G78
import Direct300.Search

namespace Direct300.S7735
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26726163629 26729463471 90053122987 90064766937

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7735
