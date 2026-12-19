import Joins.G73
import Direct300.Search

namespace Direct300.S7272
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25196319130 25199627768 84661974412 84673618363

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7272
