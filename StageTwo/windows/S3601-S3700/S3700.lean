import Joins.G37
import Direct300.Search

namespace Direct300.S3700
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13221661301 13225069625 43069075859 43080720872

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3700
