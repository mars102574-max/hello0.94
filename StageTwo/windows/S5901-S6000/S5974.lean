import Joins.G60
import Direct300.Search

namespace Direct300.S5974
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20883963049 20887300012 69548128085 69559772033

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5974
