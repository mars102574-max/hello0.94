import Joins.G55
import Direct300.Search

namespace Direct300.S5443
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19108484612 19111835152 63365190950 63376834898

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5443
