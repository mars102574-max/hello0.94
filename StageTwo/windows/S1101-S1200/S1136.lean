import Joins.G12
import Direct300.Search

namespace Direct300.S1136
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4291859820 4295452580 13212027994 13223659964

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1136
