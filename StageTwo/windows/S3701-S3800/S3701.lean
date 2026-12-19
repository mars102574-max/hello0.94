import Joins.G38
import Direct300.Search

namespace Direct300.S3701
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13225069625 13228477907 43080720872 43092365879

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3701
