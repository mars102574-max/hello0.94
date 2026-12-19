import Joins.G35
import Direct300.Search

namespace Direct300.S3405
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12214365278 12217786228 39633798078 39645443090

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3405
