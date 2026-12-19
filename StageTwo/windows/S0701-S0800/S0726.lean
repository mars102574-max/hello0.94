import Joins.G08
import Direct300.Search

namespace Direct300.S0726
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2804338810 2808008291 8442920451 8454552422

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0726
