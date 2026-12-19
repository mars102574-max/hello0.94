import Joins.G56
import Direct300.Search

namespace Direct300.S5504
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19312818547 19316167456 64075471865 64087115813

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5504
