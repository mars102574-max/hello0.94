import Joins.G07
import Direct300.Search

namespace Direct300.S0680
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2635275979 2638956943 7907849848 7919481816

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0680
