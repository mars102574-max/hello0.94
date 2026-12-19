import Joins.G36
import Direct300.Search

namespace Direct300.S3588
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12839667233 12843080216 41764834806 41776479813

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3588
