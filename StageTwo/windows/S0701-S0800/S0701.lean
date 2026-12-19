import Joins.G08
import Direct300.Search

namespace Direct300.S0701
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2712522473 2716198093 8152121210 8163753181

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0701
