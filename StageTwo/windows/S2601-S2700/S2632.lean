import Joins.G27
import Direct300.Search

namespace Direct300.S2632
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9555316122 9558776790 30632205790 30643850800

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2632
