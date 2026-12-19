import Joins.G35
import Direct300.Search

namespace Direct300.S3402
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12204102161 12207523245 39598863051 39610508061

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3402
