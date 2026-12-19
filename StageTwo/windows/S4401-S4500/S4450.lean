import Joins.G45
import Direct300.Search

namespace Direct300.S4450
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15767149544 15770529835 51802749191 51814393138

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4450
