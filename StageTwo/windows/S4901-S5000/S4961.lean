import Joins.G50
import Direct300.Search

namespace Direct300.S4961
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17490287149 17493651321 57752807336 57764451285

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4961
