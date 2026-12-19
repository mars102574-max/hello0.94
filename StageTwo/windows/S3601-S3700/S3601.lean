import Joins.G37
import Direct300.Search

namespace Direct300.S3601
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12884032724 12887445159 41916219927 41927864937

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3601
