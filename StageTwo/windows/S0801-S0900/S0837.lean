import Joins.G09
import Direct300.Search

namespace Direct300.S0837
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3210255946 3213900704 9734069080 9745701046

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0837
