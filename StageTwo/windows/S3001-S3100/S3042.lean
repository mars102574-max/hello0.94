import Joins.G31
import Direct300.Search

namespace Direct300.S3042
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10969480127 10972918354 35406659657 35418304666

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3042
