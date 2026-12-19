import Joins.G50
import Direct300.Search

namespace Direct300.S4980
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17554201340 17557564948 57974042377 57985686326

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4980
