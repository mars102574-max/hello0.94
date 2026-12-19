import Joins.G35
import Direct300.Search

namespace Direct300.S3401
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12200681032 12204102161 39587218042 39598863051

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3401
