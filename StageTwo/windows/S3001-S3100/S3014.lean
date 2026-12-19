import Joins.G31
import Direct300.Search

namespace Direct300.S3014
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10873189138 10876628790 35080599392 35092244401

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3014
