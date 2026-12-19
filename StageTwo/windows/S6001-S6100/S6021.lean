import Joins.G61
import Direct300.Search

namespace Direct300.S6021
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21040774123 21044109949 70095393705 70107037657

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6021
