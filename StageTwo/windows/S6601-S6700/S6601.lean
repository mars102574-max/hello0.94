import Joins.G67
import Direct300.Search

namespace Direct300.S6601
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22971638508 22974961034 76848884361 76860528311

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6601
