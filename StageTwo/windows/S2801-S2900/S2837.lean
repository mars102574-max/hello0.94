import Joins.G29
import Direct300.Search

namespace Direct300.S2837
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10263547293 10266996299 33019432724 33031077733

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2837
