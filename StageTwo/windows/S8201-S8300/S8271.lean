import Joins.G83
import Direct300.Search

namespace Direct300.S8271
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28492307587 28495597932 96294279868 96305923817

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8271
