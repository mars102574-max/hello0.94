import Joins.G38
import Direct300.Search

namespace Direct300.S3712
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13262558483 13265966316 43208815972 43220460981

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3712
