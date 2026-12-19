import Joins.G35
import Direct300.Search

namespace Direct300.S3412
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12238310985 12241731621 39715313146 39726958155

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3412
