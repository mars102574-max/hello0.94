import Joins.G38
import Direct300.Search

namespace Direct300.S3787
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13518033622 13521438429 44082191683 44093836688

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3787
