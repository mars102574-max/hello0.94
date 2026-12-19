import Joins.G36
import Direct300.Search

namespace Direct300.S3583
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12822601679 12826014875 41706609756 41718254768

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3583
