import Joins.G29
import Direct300.Search

namespace Direct300.S2818
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10198005771 10201455819 32798177544 32809822553

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2818
