import Joins.G69
import Direct300.Search

namespace Direct300.S6802
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23639032300 23642350511 79189318191 79200962142

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6802
