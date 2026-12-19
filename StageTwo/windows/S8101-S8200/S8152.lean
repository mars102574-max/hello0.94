import Joins.G82
import Direct300.Search

namespace Direct300.S8152
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28100633853 28103926248 94908649889 94920293840

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8152
