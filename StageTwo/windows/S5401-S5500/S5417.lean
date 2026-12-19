import Joins.G55
import Direct300.Search

namespace Direct300.S5417
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19021361099 19024712341 63062448264 63074092214

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5417
