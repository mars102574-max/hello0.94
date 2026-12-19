import Joins.G82
import Direct300.Search

namespace Direct300.S8154
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28107218625 28110510985 94931937788 94943581738

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8154
