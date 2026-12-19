import Joins.G38
import Direct300.Search

namespace Direct300.S3724
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13303449792 13306857137 43348556085 43360201095

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3724
