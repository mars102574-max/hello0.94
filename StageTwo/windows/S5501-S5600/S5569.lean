import Joins.G56
import Direct300.Search

namespace Direct300.S5569
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19530442600 19533789792 64832328575 64843972523

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5569
