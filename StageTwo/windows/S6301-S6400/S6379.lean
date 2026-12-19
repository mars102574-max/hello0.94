import Joins.G64
import Direct300.Search

namespace Direct300.S6379
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22233490918 22236818378 74263927595 74275571540

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6379
