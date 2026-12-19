import Joins.G31
import Direct300.Search

namespace Direct300.S3062
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11038235073 11041672291 35639559846 35651204854

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3062
