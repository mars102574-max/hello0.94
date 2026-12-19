import Joins.G76
import Direct300.Search

namespace Direct300.S7519
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26012962825 26016266697 87538029916 87549673866

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7519
