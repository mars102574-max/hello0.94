import Joins.G31
import Direct300.Search

namespace Direct300.S3030
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10928217445 10931656281 35266919543 35278564551

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3030
