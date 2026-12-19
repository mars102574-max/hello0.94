import Joins.G05
import Direct300.Search

namespace Direct300.S0412
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1637737114 1641508340 4790481992 4802113960

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0412
