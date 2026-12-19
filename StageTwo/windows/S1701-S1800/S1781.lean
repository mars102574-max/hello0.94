import Joins.G18
import Direct300.Search

namespace Direct300.S1781
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6585742048 6589264714 20722302766 20733947775

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1781
