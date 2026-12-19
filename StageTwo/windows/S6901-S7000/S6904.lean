import Joins.G70
import Direct300.Search

namespace Direct300.S6904
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23977381536 23980697610 80377001030 80388644982

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6904
