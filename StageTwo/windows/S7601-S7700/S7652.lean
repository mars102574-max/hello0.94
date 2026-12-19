import Joins.G77
import Direct300.Search

namespace Direct300.S7652
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26452212487 26455513862 89086675188 89098319135

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7652
