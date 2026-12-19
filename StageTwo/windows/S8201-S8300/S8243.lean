import Joins.G83
import Direct300.Search

namespace Direct300.S8243
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28400170974 28403461799 95968249286 95979893237

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8243
