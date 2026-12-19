import Joins.G38
import Direct300.Search

namespace Direct300.S3717
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13279597241 13283004871 43267041020 43278686031

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3717
