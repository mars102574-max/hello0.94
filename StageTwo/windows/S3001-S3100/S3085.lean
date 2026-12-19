import Joins.G31
import Direct300.Search

namespace Direct300.S3085
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11117278405 11120714472 35907395061 35919040073

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3085
