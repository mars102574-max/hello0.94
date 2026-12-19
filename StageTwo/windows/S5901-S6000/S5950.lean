import Joins.G60
import Direct300.Search

namespace Direct300.S5950
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20803868617 20807206165 69268673299 69280317247

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5950
