import Joins.G10
import Direct300.Search

namespace Direct300.S0935
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3566501204 3570126945 10874002102 10885634071

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0935
