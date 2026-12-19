import Joins.G92
import Direct300.Search

namespace Direct300.S9131
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31315917608 31319194031 106308076358 106319720309

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9131
