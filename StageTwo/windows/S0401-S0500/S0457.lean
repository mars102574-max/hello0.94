import Joins.G05
import Direct300.Search

namespace Direct300.S0457
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1807015730 1810767934 5313920623 5325552592

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0457
