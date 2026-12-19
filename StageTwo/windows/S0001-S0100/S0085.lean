import Joins.G01
import Direct300.Search

namespace Direct300.S0085
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 363859720 367884871 977197848 988652125

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0085
