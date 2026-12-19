import Joins.G02
import Direct300.Search

namespace Direct300.S0151
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 630321518 634293393 1747940825 1759589339

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0151
