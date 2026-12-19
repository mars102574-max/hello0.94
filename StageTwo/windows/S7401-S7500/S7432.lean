import Joins.G75
import Direct300.Search

namespace Direct300.S7432
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25725453143 25728758674 86525006318 86536650269

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7432
