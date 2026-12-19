import Joins.G88
import Direct300.Search

namespace Direct300.S8726
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29987683808 29990966601 101592276850 101603920798

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8726
