import Joins.G78
import Direct300.Search

namespace Direct300.S7718
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26670063512 26673363666 89855175848 89866819796

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7718
