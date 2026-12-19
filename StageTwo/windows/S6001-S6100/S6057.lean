import Joins.G61
import Direct300.Search

namespace Direct300.S6057
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21160848682 21164183643 70514575884 70526219836

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6057
