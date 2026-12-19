import Joins.G10
import Direct300.Search

namespace Direct300.S0915
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3493947682 3497577122 10641362711 10652994680

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0915
