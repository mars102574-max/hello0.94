import Joins.G31
import Direct300.Search

namespace Direct300.S3024
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10907583360 10911022501 35197049487 35208694495

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3024
