import Joins.G35
import Direct300.Search

namespace Direct300.S3411
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12234890304 12238310985 39703668136 39715313146

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3411
