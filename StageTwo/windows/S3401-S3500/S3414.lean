import Joins.G35
import Direct300.Search

namespace Direct300.S3414
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12245152213 12248572760 39738603166 39750248174

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3414
