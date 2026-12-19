import Joins.G82
import Direct300.Search

namespace Direct300.S8153
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28103926248 28107218625 94920293840 94931937788

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8153
