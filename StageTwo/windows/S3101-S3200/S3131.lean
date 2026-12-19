import Joins.G32
import Direct300.Search

namespace Direct300.S3131
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11275286131 11278719922 36443065496 36454710506

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3131
