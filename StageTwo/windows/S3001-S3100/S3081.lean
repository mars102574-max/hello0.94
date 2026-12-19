import Joins.G31
import Direct300.Search

namespace Direct300.S3081
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11103533640 11106969906 35860815024 35872460033

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3081
