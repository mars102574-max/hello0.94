import Joins.G01
import Direct300.Search

namespace Direct300.S0042
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 186504290 190772321 481046594 492742029

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0042
