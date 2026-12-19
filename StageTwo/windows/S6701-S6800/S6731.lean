import Joins.G68
import Direct300.Search

namespace Direct300.S6731
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23403385162 23406704881 78362597783 78374241734

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6731
