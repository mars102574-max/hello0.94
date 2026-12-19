import Joins.G50
import Direct300.Search

namespace Direct300.S4928
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17379252735 17382617893 57368557006 57380200955

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4928
