import Joins.G58
import Direct300.Search

namespace Direct300.S5719
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20032231039 20035574351 66578920987 66590564934

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5719
