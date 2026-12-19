import Joins.G38
import Direct300.Search

namespace Direct300.S3762
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13432900426 13436306235 43791066446 43802711456

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3762
