import Joins.G44
import Direct300.Search

namespace Direct300.S4370
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15496616696 15500000000 50871232179 50882877185

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4370
