import Joins.G12
import Direct300.Search

namespace Direct300.S1124
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4248735125 4252329669 13072444357 13084076328

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1124
