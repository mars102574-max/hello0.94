import Joins.G31
import Direct300.Search

namespace Direct300.S3070
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11065731412 11069168228 35732719922 35744364930

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3070
