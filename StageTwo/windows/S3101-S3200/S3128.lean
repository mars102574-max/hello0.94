import Joins.G32
import Direct300.Search

namespace Direct300.S3128
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11264984463 11268418401 36408130469 36419775476

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3128
