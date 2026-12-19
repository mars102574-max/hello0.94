import Joins.G20
import Direct300.Search

namespace Direct300.S1948
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7172810859 7176319106 22667019340 22678664350

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1948
