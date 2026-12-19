import Joins.G31
import Direct300.Search

namespace Direct300.S3016
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10880068391 10883507941 35103889411 35115534420

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3016
