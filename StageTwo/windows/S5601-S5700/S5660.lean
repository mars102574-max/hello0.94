import Joins.G57
import Direct300.Search

namespace Direct300.S5660
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19834930291 19838275117 65891927970 65903571921

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5660
