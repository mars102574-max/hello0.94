import Joins.G45
import Direct300.Search

namespace Direct300.S4413
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15642055137 15645436673 51371923063 51383567012

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4413
