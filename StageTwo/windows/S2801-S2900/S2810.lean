import Joins.G29
import Direct300.Search

namespace Direct300.S2810
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10170403406 10173853894 32705017471 32716662477

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2810
