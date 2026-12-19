import Joins.G22
import Direct300.Search

namespace Direct300.S2120
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7775056668 7778551409 24669960962 24681605975

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2120
