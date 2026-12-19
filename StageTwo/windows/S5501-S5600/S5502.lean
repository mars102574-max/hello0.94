import Joins.G56
import Direct300.Search

namespace Direct300.S5502
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19306120648 19309469611 64052183965 64063827915

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5502
