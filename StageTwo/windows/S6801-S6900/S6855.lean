import Joins.G69
import Direct300.Search

namespace Direct300.S6855
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23814868425 23818185520 79806447512 79818091460

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6855
