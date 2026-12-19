import Joins.G05
import Direct300.Search

namespace Direct300.S0440
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1743166250 1746925389 5116177142 5127809110

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0440
