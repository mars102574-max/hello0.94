import Joins.G37
import Direct300.Search

namespace Direct300.S3640
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13017086566 13020497367 42370375295 42382020306

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3640
