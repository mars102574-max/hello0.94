import Joins.G58
import Direct300.Search

namespace Direct300.S5744
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20115806218 20119148895 66870019720 66881663670

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5744
