import Joins.G01
import Direct300.Search

namespace Direct300.S0014
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 63764453 68309614 153574428 165269862

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0014
