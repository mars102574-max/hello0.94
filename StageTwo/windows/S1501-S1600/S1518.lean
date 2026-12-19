import Joins.G16
import Direct300.Search

namespace Direct300.S1518
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5655948765 5659497426 17659665288 17671310298

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1518
