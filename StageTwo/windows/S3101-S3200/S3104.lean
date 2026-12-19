import Joins.G32
import Direct300.Search

namespace Direct300.S3104
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11182555161 11185990284 36128650239 36140295251

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3104
