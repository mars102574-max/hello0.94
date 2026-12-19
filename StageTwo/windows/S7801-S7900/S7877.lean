import Joins.G79
import Direct300.Search

namespace Direct300.S7877
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27194558355 27197855612 91706563804 91718207751

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7877
