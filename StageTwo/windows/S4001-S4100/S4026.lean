import Joins.G41
import Direct300.Search

namespace Direct300.S4026
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14330672930 14334068515 46865348935 46876993945

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4026
