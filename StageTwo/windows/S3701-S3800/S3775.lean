import Joins.G38
import Direct300.Search

namespace Direct300.S3775
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13477172811 13480578099 43942451567 43954096578

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3775
