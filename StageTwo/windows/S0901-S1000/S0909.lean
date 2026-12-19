import Joins.G10
import Direct300.Search

namespace Direct300.S0909
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3472167100 3475797667 10571570890 10583202859

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0909
