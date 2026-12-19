import Joins.G77
import Direct300.Search

namespace Direct300.S7636
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26399387949 26402689622 88900371997 88912015946

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7636
