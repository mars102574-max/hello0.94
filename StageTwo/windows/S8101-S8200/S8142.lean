import Joins.G82
import Direct300.Search

namespace Direct300.S8142
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28067708951 28071001519 94792210397 94803854345

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8142
