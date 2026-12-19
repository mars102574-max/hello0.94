import Joins.G35
import Direct300.Search

namespace Direct300.S3403
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12207523245 12210944284 39610508061 39622153070

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3403
