import Joins.G02
import Direct300.Search

namespace Direct300.S0175
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 725292601 729234545 2027505152 2039153665

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0175
