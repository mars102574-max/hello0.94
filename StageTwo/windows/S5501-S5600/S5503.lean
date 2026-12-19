import Joins.G56
import Direct300.Search

namespace Direct300.S5503
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19309469611 19312818547 64063827915 64075471865

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5503
