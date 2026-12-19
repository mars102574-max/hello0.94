import Joins.G50
import Direct300.Search

namespace Direct300.S4948
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17446550201 17449914760 57601435995 57613079943

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4948
