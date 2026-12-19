import Joins.G78
import Direct300.Search

namespace Direct300.S7721
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26679963919 26683264018 89890107695 89901751644

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7721
