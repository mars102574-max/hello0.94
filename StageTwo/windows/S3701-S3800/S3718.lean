import Joins.G38
import Direct300.Search

namespace Direct300.S3718
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13283004871 13286412459 43278686031 43290331038

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3718
