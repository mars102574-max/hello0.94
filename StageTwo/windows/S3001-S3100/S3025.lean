import Joins.G31
import Direct300.Search

namespace Direct300.S3025
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10911022501 10914461592 35208694495 35220339507

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3025
