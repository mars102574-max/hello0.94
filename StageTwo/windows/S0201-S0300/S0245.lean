import Joins.G03
import Direct300.Search

namespace Direct300.S0245
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 998986052 1002865243 2843500489 2855160755

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0245
