import Joins.G08
import Direct300.Search

namespace Direct300.S0705
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2727223453 2730898075 8198649089 8210281060

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0705
