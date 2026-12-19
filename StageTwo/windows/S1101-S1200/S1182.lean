import Joins.G12
import Direct300.Search

namespace Direct300.S1182
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4456976011 4460562119 13747098597 13758730567

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1182
