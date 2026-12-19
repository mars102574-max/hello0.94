import Joins.G31
import Direct300.Search

namespace Direct300.S3032
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10935095066 10938533801 35290209560 35301854572

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3032
