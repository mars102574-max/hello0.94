import Joins.G38
import Direct300.Search

namespace Direct300.S3742
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13364775789 13368182404 43558166255 43569811265

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3742
