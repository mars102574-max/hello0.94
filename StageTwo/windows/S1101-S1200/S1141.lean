import Joins.G12
import Direct300.Search

namespace Direct300.S1141
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4309822145 4313414168 13270187844 13281819813

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1141
