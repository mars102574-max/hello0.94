import Joins.G33
import Direct300.Search

namespace Direct300.S3240
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11649284112 11652712653 37712371524 37724016532

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3240
