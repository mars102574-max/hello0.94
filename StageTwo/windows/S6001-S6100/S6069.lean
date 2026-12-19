import Joins.G61
import Direct300.Search

namespace Direct300.S6069
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21200866625 21204201299 70654303276 70665947229

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6069
