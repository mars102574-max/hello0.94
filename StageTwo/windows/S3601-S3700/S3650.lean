import Joins.G37
import Direct300.Search

namespace Direct300.S3650
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13051192699 13054603083 42486825390 42498470397

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3650
