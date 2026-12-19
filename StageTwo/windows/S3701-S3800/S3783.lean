import Joins.G38
import Direct300.Search

namespace Direct300.S3783
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13504413991 13507818959 44035611643 44047256653

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3783
