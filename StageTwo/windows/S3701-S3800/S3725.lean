import Joins.G38
import Direct300.Search

namespace Direct300.S3725
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13306857137 13310264441 43360201095 43371846105

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3725
