import Joins.G08
import Direct300.Search

namespace Direct300.S0796
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3060639969 3064293418 9257158324 9268790294

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0796
