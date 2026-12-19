import Joins.G38
import Direct300.Search

namespace Direct300.S3756
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13412464727 13415870777 43721196387 43732841396

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3756
