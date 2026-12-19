import Joins.G81
import Direct300.Search

namespace Direct300.S8090
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27896471384 27899764860 94186725026 94198368977

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8090
