import Joins.G52
import Direct300.Search

namespace Direct300.S5137
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18081929032 18085288066 59802142433 59813786381

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5137
