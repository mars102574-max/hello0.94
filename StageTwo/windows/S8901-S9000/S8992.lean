import Joins.G90
import Direct300.Search

namespace Direct300.S8992
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30860344723 30863623297 104689567391 104701211341

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8992
