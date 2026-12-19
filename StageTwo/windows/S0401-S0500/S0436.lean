import Joins.G05
import Direct300.Search

namespace Direct300.S0436
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1728125512 1731886326 5069649261 5081281232

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0436
