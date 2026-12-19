import Joins.G78
import Direct300.Search

namespace Direct300.S7786
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26894432166 26897731074 90646964406 90658608357

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7786
