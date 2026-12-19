import Joins.G71
import Direct300.Search

namespace Direct300.S7069
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24524254768 24527567455 82298252683 82309896632

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7069
