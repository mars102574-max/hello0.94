import Joins.G76
import Direct300.Search

namespace Direct300.S7524
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26029481994 26032785771 87596249662 87607893611

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7524
