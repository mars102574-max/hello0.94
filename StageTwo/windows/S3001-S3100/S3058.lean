import Joins.G31
import Direct300.Search

namespace Direct300.S3058
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11024485697 11027923117 35592979806 35604624818

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3058
