import Joins.G36
import Direct300.Search

namespace Direct300.S3520
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12607484384 12610900275 40972974164 40984619173

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3520
