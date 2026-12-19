import Joins.G22
import Direct300.Search

namespace Direct300.S2121
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7778551409 7782046074 24681605975 24693250983

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2121
