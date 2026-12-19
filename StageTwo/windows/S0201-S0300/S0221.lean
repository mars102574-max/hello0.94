import Joins.G03
import Direct300.Search

namespace Direct300.S0221
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 905637409 909536812 2563654097 2575314366

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0221
