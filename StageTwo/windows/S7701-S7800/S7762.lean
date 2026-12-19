import Joins.G78
import Direct300.Search

namespace Direct300.S7762
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26815252905 26818552251 90367509622 90379153571

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7762
