import Joins.G36
import Direct300.Search

namespace Direct300.S3560
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12744086461 12747500635 41438774540 41450419550

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3560
