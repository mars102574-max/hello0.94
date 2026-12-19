import Joins.G31
import Direct300.Search

namespace Direct300.S3012
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10866309681 10869749435 35057309375 35068954383

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3012
