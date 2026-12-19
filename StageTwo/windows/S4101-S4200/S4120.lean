import Joins.G42
import Direct300.Search

namespace Direct300.S4120
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14649696063 14653088182 47959979821 47971624830

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4120
