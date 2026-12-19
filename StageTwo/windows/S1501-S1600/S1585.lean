import Joins.G16
import Direct300.Search

namespace Direct300.S1585
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5893474097 5897015695 18439880917 18451525930

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1585
